import Std

/-! Конечная модель SKILL.ru.md. Варианты перечисляются без повторов;
при подсчёте путей разные первые действия различают даже при общем преемнике. -/
namespace DOF

variable {α β : Type}

-- §2. Координаты имеют локальные имена из α. Пустой набор координат
-- допускает один пустой кортеж, а пустое меню не допускает ни одного.
def tuples : List (List α) → List (List α)
  | [] => [[]]
  | p :: ps => p.flatMap fun a => (tuples ps).map (a :: ·)

def volume : List (List α) → Nat
  | [] => 1
  | p :: ps => p.length * volume ps

theorem productCount (ps : List (List α)) : (tuples ps).length = volume ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [tuples, volume]
    induction p with
    | nil => simp
    | cons a p hp => simp only [List.flatMap_cons, List.length_append, List.length_map,
        ih, hp, List.length_cons, Nat.succ_mul]; omega

def feasible (u : List α) (c : α → Bool) := u.filter fun a => !(c a)

private theorem partition (u : List α) (c : α → Bool) :
    (feasible u c).length + (u.filter c).length = u.length := by
  unfold feasible
  induction u with
  | nil => rfl
  | cons a u ih => cases h : c a <;> simp [h] <;> omega

theorem omegaFormula (ps : List (List α)) (c : List α → Bool) :
    (feasible (tuples ps) c).length = volume ps - ((tuples ps).filter c).length := by
  have h := partition (tuples ps) c
  rw [productCount] at h
  omega

-- §3. v — узел с историей; a — совместный вариант, не адрес преемника.
structure Model (V A : Type) where
  menu : V → List A
  unique : ∀ v, (menu v).Nodup
  next : V → A → V
  time : V → Nat

variable {V A W B : Type}

def paths (m : Model V A) : Nat → V → List (List A)
  | 0, _ => [[]]
  | k+1, v => (m.menu v).flatMap fun a => (paths m k (m.next v a)).map (a :: ·)

theorem recurrence (m : Model V A) (k : Nat) (v : V) :
    (paths m (k+1) v).length =
      ((m.menu v).map fun a => (paths m k (m.next v a)).length).sum := by
  simp only [paths, List.length_flatMap, List.length_map]

theorem oneStep (m : Model V A) (v : V) : (paths m 1 v).length = (m.menu v).length := by
  rw [recurrence]
  generalize m.menu v = l
  induction l <;> simp_all [paths, Nat.add_comm]

-- §6. Достаточно локального соответствия осуществимых действий и переходов.
-- Сохранение полномочий и информации усиливает эти предпосылки, но для
-- самого численного равенства не требуется. Перестановка списка допустима.
structure Renaming (m : Model V A) (n : Model W B) where
  node : V → W
  act : V → A → B
  menus : ∀ v, ((m.menu v).map (act v)).Perm (n.menu (node v))
  step : ∀ v a, a ∈ m.menu v → node (m.next v a) = n.next (node v) (act v a)
  clock : ∀ v, n.time (node v) = m.time v

variable {m : Model V A} {n : Model W B}

theorem renameOmega (f : Renaming m n) (v : V) :
    (m.menu v).length = (n.menu (f.node v)).length := by
  simpa using (f.menus v).length_eq

-- Срез по сроку: учитываем события до τ включительно. Если до срока
-- событий больше нет, остаётся одна история без нового выбора.
-- fuel — верхняя граница числа событий, а не физическое время.
def due (s : Model V A) (τ : Nat) (v : V) :=
  (s.menu v).filter fun a => decide (s.time (s.next v a) ≤ τ)

def byTime (s : Model V A) (τ : Nat) : Nat → V → Nat
  | 0, _ => 1
  | k+1, v => if (due s τ v).isEmpty then 1 else
      ((due s τ v).map fun a => byTime s τ k (s.next v a)).sum

private theorem renamedDue (f : Renaming m n) (τ : Nat) (v : V) :
    ((due m τ v).map (f.act v)).Perm (due n τ (f.node v)) := by
  unfold due
  apply List.Perm.trans _ ((f.menus v).filter _)
  generalize hx : m.menu v = l
  have sub : l ⊆ m.menu v := hx ▸ List.Subset.refl _
  clear hx
  induction l with
  | nil => exact .nil
  | cons a l ih =>
    have he := f.step v a (sub (by simp))
    have ht : n.time (n.next (f.node v) (f.act v a)) = m.time (m.next v a) := by
      rw [← he, f.clock]
    have tail := ih (fun _ h => sub (List.mem_cons_of_mem _ h))
    by_cases h : m.time (m.next v a) ≤ τ
    · simpa [ht, h] using List.Perm.cons (f.act v a) tail
    · simpa [ht, h] using tail

theorem renameHistories (f : Renaming m n) (τ k : Nat) (v : V) :
    byTime m τ k v = byTime n τ k (f.node v) := by
  induction k generalizing v with
  | zero => rfl
  | succ k ih =>
    have p := renamedDue f τ v
    have he : (due m τ v).isEmpty = (due n τ (f.node v)).isEmpty := by
      simpa using p.isEmpty_eq
    rw [byTime, byTime, he]
    split
    · rfl
    · refine Eq.trans ?_ (p.map (fun b => byTime n τ k (n.next (f.node v) b))).sum_nat
      rw [List.map_map]
      apply congrArg List.sum
      apply List.map_congr_left
      intro a ha
      rw [ih, f.step v a (List.mem_filter.mp ha).1]
      rfl

-- §7. Удаление добавленной координаты восстанавливает старый кортеж.
theorem passive (old : List α) (new : List (α × β)) (p : α → β)
    (h : new.Perm (old.map fun a => (a, p a))) : new.length = old.length := by
  simpa using h.length_eq

theorem mutualAid (a : α) (p : List α) (others : List (List α))
    (fresh : a ∉ p) (nd : p.Nodup) :
    (a :: p).Nodup ∧ (tuples ((a :: p) :: others)).length = (tuples (p :: others)).length + volume others := by
  refine ⟨List.nodup_cons.mpr ⟨fresh, nd⟩, ?_⟩
  simp only [productCount, volume, List.length_cons, Nat.succ_mul]

-- §8. Считаем освобождённые сочетания, а не число снятых запретов.
theorem removeConflicts (u : List α) (c d : α → Bool)
    (sub : ∀ a ∈ u, d a = true → c a = true) :
    (feasible u d).length = (feasible u c).length +
      (u.filter fun a => c a && !(d a)).length := by
  unfold feasible
  induction u with
  | nil => rfl
  | cons a u ih =>
    have ha := sub a (by simp)
    have ht := ih (fun x hx => sub x (List.mem_cons_of_mem _ hx))
    cases hc : c a <;> cases hd : d a <;> simp [hc, hd] at ha ⊢ <;> omega

-- §8–10. Инъекция между конечными перечислениями без повторов.
structure Embeds (xs : List α) (ys : List β) (f : α → β) : Prop where
  into : ∀ a ∈ xs, f a ∈ ys
  inj : ∀ a ∈ xs, ∀ b ∈ xs, f a = f b → a = b

private theorem bound {xs : List α} {ys : List β} {f : α → β}
    (nd : xs.Nodup) (e : Embeds xs ys f) : xs.length ≤ ys.length := by
  classical
  induction xs generalizing ys with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp nd
    have hit := e.into a (by simp)
    have rest : Embeds xs (ys.erase (f a)) f := by
      constructor
      · intro b hb
        have ne : f b ≠ f a := by
          intro h
          exact fresh ((e.inj b (by simp [hb]) a (by simp) h) ▸ hb)
        exact (List.mem_erase_of_ne ne).mpr (e.into b (by simp [hb]))
      · exact fun b hb c hc => e.inj b (by simp [hb]) c (by simp [hc])
    have h := ih tail rest
    rw [List.length_erase_of_mem hit] at h
    have pos := List.length_pos_of_mem hit
    simp only [List.length_cons]; omega

private theorem strictBound {xs : List α} {ys : List β} {f : α → β}
    (nd : xs.Nodup) (e : Embeds xs ys f) (extra : ∃ y ∈ ys, ∀ x ∈ xs, f x ≠ y) :
    xs.length < ys.length := by
  classical
  obtain ⟨y, hy, miss⟩ := extra
  have rest : Embeds xs (ys.erase y) f :=
    ⟨fun x hx => (List.mem_erase_of_ne (miss x hx)).mpr (e.into x hx), e.inj⟩
  have h := bound nd rest
  rw [List.length_erase_of_mem hy] at h
  have pos := List.length_pos_of_mem hy
  omega

theorem safer (xs ys : List α) (nd : xs.Nodup) (sub : xs ⊆ ys)
    (extra : ∃ y ∈ ys, y ∉ xs) : xs.length < ys.length := by
  obtain ⟨y, hy, miss⟩ := extra
  exact strictBound (f := id) nd ⟨fun _ h => sub h, fun _ _ _ _ h => h⟩
    ⟨y, hy, fun x hx h => miss ((show x = y from h) ▸ hx)⟩

-- D — тип проверяемых сроков; истории могут иметь разные типы в двух режимах.
structure Profile (D H : Type) where
  histories : D → List H
  distinct : ∀ t, (histories t).Nodup

variable {D : Type} (S : Profile D β) (L : Profile D α) (f : D → α → β)

def Dominates := ∀ t, (L.histories t).length ≤ (S.histories t).length
def Strict := Dominates S L ∧ ∃ t, (L.histories t).length < (S.histories t).length

theorem preservation (e : ∀ t, Embeds (L.histories t) (S.histories t) (f t)) :
    Dominates S L := fun t => bound (L.distinct t) (e t)

theorem strictPreservation (e : ∀ t, Embeds (L.histories t) (S.histories t) (f t))
    (extra : ∃ t, ∃ y ∈ S.histories t, ∀ x ∈ L.histories t, f t x ≠ y) : Strict S L := by
  obtain ⟨t, ht⟩ := extra
  exact ⟨preservation S L f e, t, strictBound (L.distinct t) (e t) ht⟩

-- §10. Разные действия из корня, у каждого преемника два продолжения.
private def fork : Model Nat Bool where
  menu _ := [false, true]
  unique _ := by decide
  next v a := 2*v + 1 + a.toNat
  time v := if v = 0 then 0 else if v ≤ 2 then 1 else if v ≤ 6 then 2 else v

theorem choiceWitness : false ∈ fork.menu 0 ∧ true ∈ fork.menu 0 ∧
    fork.time (fork.next 0 false) = fork.time (fork.next 0 true) ∧
    fork.next 0 false ≠ fork.next 0 true ∧
    (paths fork 1 (fork.next 0 false)).length = 2 ∧
    (paths fork 1 (fork.next 0 true)).length = 2 := by decide

-- Воспроизведение необратимых планов обратимыми — частный случай §9.
theorem reversibility (e : ∀ t, Embeds (L.histories t) (S.histories t) (f t))
    (extra : ∃ t, ∃ y ∈ S.histories t, ∀ x ∈ L.histories t, f t x ≠ y) : Strict S L :=
  strictPreservation S L f e extra

-- §11. Перечисляем сами пары, исключая ровно (0,0).
private def pairs (a b : Nat) := feasible (tuples [List.range a, List.range b]) (· == [0,0])

private def firstChoices (a b : Nat) := ((pairs a b).filterMap List.head?).eraseDups

theorem individualLoss : (pairs 3 4).length = 11 ∧ (pairs 2 7).length = 13 ∧
    (pairs 3 4).length < (pairs 2 7).length ∧
    (firstChoices 2 7).length < (firstChoices 3 4).length ∧
    1 < (firstChoices 2 7).length := by decide

theorem meeting : (∃ a b : Bool, (a && b) = true) ∧ ¬ (∃ a : Bool, ∀ b : Bool, (a && b) = true) := by
  refine ⟨⟨true, true, rfl⟩, ?_⟩
  rintro ⟨a, h⟩
  cases a <;> have := h false <;> contradiction

end DOF
