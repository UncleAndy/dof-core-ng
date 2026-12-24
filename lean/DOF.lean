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

-- §9.1. Проекция забывает K, но сохраняет действия остальных и сроки.
-- Разные истории L не могут слиться: проекция восстанавливает оригинал.
theorem redundantCollapse (project : D → β → α)
    (liftable : ∀ t, ∀ x ∈ L.histories t, ∃ y ∈ S.histories t, project t y = x)
    (more : ∃ t, ∃ y ∈ S.histories t,
      project t y ∉ L.histories t ∨ ∃ z ∈ S.histories t, z ≠ y ∧ project t z = project t y) :
    Strict S L := by
  classical
  let pick (t : D) (x : α) (hx : x ∈ L.histories t) := (liftable t x hx).choose
  let g (t : D) (x : α) := if h : x ∈ L.histories t then some (pick t x h) else none
  -- Option позволяет обойтись без фиктивной истории даже при пустом S.
  have good (t : D) (x : α) (hx : x ∈ L.histories t) :
      ∃ y ∈ S.histories t, g t x = some y ∧ project t y = x := by
    exact ⟨pick t x hx, (liftable t x hx).choose_spec.1, by simp [g, hx],
      (liftable t x hx).choose_spec.2⟩
  have emb (t : D) : Embeds (L.histories t) ((S.histories t).map some) (g t) := by
    constructor
    · intro x hx
      obtain ⟨y, hy, eq, _⟩ := good t x hx
      exact List.mem_map.mpr ⟨y, hy, eq.symm⟩
    · intro x hx w hw h
      obtain ⟨y, _, ey, py⟩ := good t x hx
      obtain ⟨z, _, ez, pz⟩ := good t w hw
      rw [ey, ez] at h
      exact py.symm.trans ((congrArg (project t) (Option.some.inj h)).trans pz)
  refine ⟨fun t => by simpa using bound (L.distinct t) (emb t), ?_⟩
  obtain ⟨t, y, hy, h⟩ := more
  have inv (x : α) (hx : x ∈ L.histories t) (b : β) (hb : g t x = some b) : project t b = x := by
    obtain ⟨a, _, ha, pa⟩ := good t x hx
    exact (Option.some.inj (ha.symm.trans hb)) ▸ pa
  have miss : ∃ b ∈ S.histories t, ∀ x ∈ L.histories t, g t x ≠ some b := by
    rcases h with new | ⟨z, hz, ne, eq⟩
    · exact ⟨y, hy, fun x hx he => new ((inv x hx y he).symm ▸ hx)⟩
    by_cases chosen : g t (project t y) = some y
    · refine ⟨z, hz, ?_⟩
      intro x hx he
      rw [← inv x hx z he, eq, chosen] at he
      exact ne (Option.some.inj he.symm)
    · exact ⟨y, hy, fun x hx he => chosen (by rw [inv x hx y he]; exact he)⟩
  obtain ⟨b, hb, absent⟩ := miss
  refine ⟨t, ?_⟩
  simpa using strictBound (L.distinct t) (emb t)
    ⟨some b, List.mem_map.mpr ⟨b, hb, rfl⟩, absent⟩


-- §9.2. xs — истории L, ys — проекции историй S с сохранением кратности.
section Balance
variable [DecidableEq α]

def novel (xs ys : List α) := (ys.filter fun y => decide (y ∉ xs)).length
def multiplicity (x : α) (ys : List α) := (ys.filter fun y => decide (y = x)).length
def gains (xs ys : List α) := (xs.map fun x => multiplicity x ys - 1).sum
def blocked (xs ys : List α) := (xs.filter fun x => multiplicity x ys == 0).length

private theorem splitNovel (x : α) (xs ys : List α) (fresh : x ∉ xs) :
    novel xs ys = novel (x :: xs) ys + multiplicity x ys := by
  unfold novel multiplicity
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    simp at ih
    by_cases eq : y = x
    · subst y; simp [fresh]; omega
    · by_cases h : y ∈ xs <;> simp [eq, h] <;> omega

-- Сложение вместо вычитания в Nat: отрицательный баланс не обрезается.
theorem collapseBalance (xs ys : List α) (nd : xs.Nodup) :
    ys.length + blocked xs ys = xs.length + (novel xs ys + gains xs ys) := by
  induction xs with
  | nil => induction ys <;> simp_all [blocked, novel, gains]
  | cons x xs ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp nd
    have h := ih tail
    have splitCount := splitNovel x xs ys fresh
    unfold gains blocked at h ⊢
    by_cases z : multiplicity x ys = 0 <;> simp [z] <;> omega

theorem collapseDominanceIff (project : D → β → α) :
    let xs := L.histories
    let ys := fun t => (S.histories t).map (project t)
    let added := fun t => novel (xs t) (ys t) + gains (xs t) (ys t)
    let lost := fun t => blocked (xs t) (ys t)
    Strict S L ↔ (∀ t, lost t ≤ added t) ∧ ∃ t, lost t < added t := by
  intro xs ys added lost
  have eq (t : D) : (S.histories t).length + lost t = (L.histories t).length + added t := by
    simpa [lost, added, xs, ys] using collapseBalance (xs t) (ys t) (L.distinct t)
  constructor
  · rintro ⟨h, t, ht⟩
    exact ⟨fun u => by have := eq u; have hu := h u; omega, t, by have := eq t; omega⟩
  · rintro ⟨h, t, ht⟩
    exact ⟨fun u => by have := eq u; have hu := h u; omega, t, by have := eq t; omega⟩

end Balance


-- §9.3. Общая граница: над каждым решением с потерей есть максимальное
-- решение, либо само это решение максимально. Конечность достаточна.
section Frontier
variable {X : Type}

def MaximalIn (available : X → Prop) (better : X → X → Prop) (x : X) :=
  available x ∧ ∀ y, available y → ¬ better y x

theorem frontierIff (available : X → Prop) (better : X → X → Prop) (safe : X → Prop)
    (top : ∀ x, available x → ¬ safe x → ∃ y, MaximalIn available better y ∧
      (y = x ∨ better y x)) :
    (∀ x, MaximalIn available better x → safe x) ↔
    (∀ x, available x → ¬ safe x → ∃ y, available y ∧ safe y ∧ better y x) := by
  constructor
  · intro h x hx bad
    obtain ⟨y, hy, rel⟩ := top x hx bad
    have sy := h y hy
    rcases rel with rfl | gt
    · exact (bad sy).elim
    · exact ⟨y, hy.1, sy, gt⟩
  · intro h x hx
    apply Classical.byContradiction
    intro bad
    obtain ⟨y, hy, _, gt⟩ := h x hx.1 bad
    exact hx.2 y hy gt

-- Точная граница применимости для всех классификаций safe сразу.
theorem frontierCriterion (available : X → Prop) (better : X → X → Prop) :
    (∀ safe : X → Prop,
      (∀ x, MaximalIn available better x → safe x) ↔
      (∀ x, available x → ¬ safe x → ∃ y, available y ∧ safe y ∧ better y x)) ↔
    (∀ x, available x → ∃ y, MaximalIn available better y ∧ (y = x ∨ better y x)) := by
  classical
  constructor
  · intro h x hx
    by_cases top : MaximalIn available better x
    · exact ⟨x, top, .inl rfl⟩
    obtain ⟨y, _, hy, gt⟩ := (h (MaximalIn available better)).mp (fun _ a => a) x hx top
    exact ⟨y, hy, .inr gt⟩
  · intro h safe
    exact frontierIff available better safe (fun x hx _ => h x hx)

private theorem finiteTop (r : X → X → Prop) (irr : ∀ x, ¬ r x x)
    (tr : ∀ a b c, r a b → r b c → r a c) (xs : List X) (x : X) :
    ∃ y, (y = x ∨ y ∈ xs) ∧ (y = x ∨ r y x) ∧ ∀ z ∈ xs, ¬ r z y := by
  classical
  induction xs with
  | nil => exact ⟨x, .inl rfl, .inl rfl, by simp⟩
  | cons a xs ih =>
    obtain ⟨y, mem, rel, top⟩ := ih
    by_cases h : r a y
    · refine ⟨a, .inr (by simp), .inr ?_, ?_⟩
      · rcases rel with rfl | gt
        · exact h
        · exact tr a y x h gt
      · intro z hz hz'
        rcases List.mem_cons.mp hz with rfl | inside
        · exact irr z hz'
        · exact top z inside (tr z a y hz' h)
    · refine ⟨y, mem.imp_right (List.mem_cons_of_mem _), rel, ?_⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | inside
      · exact h
      · exact top z inside

-- Решения могут иметь равные профили: строгого победителя тогда нет.
theorem allMaximalPreserveIff (xs : List X) (safe : X → Prop) (p : X → Profile D α) :
    (∀ x, MaximalIn (· ∈ xs) (fun a b => Strict (p a) (p b)) x → safe x) ↔
    (∀ x ∈ xs, ¬ safe x → ∃ y ∈ xs, safe y ∧ Strict (p y) (p x)) := by
  apply frontierIff
  intro x hx _
  have irr (a : X) : ¬ Strict (p a) (p a) := by
    rintro ⟨_, t, ht⟩
    exact Nat.lt_irrefl _ ht
  have tr (a b c : X) (h : Strict (p a) (p b)) (g : Strict (p b) (p c)) :
      Strict (p a) (p c) := by
    obtain ⟨le, t, lt⟩ := h
    exact ⟨fun u => Nat.le_trans (g.1 u) (le u), t, Nat.lt_of_le_of_lt (g.1 t) lt⟩
  obtain ⟨y, mem, rel, top⟩ := finiteTop _ irr tr xs x
  exact ⟨y, ⟨mem.elim (fun he => he ▸ hx) id, top⟩, rel⟩

-- Бесконечная цепь (1,n+2) и единственное безопасное решение (2,1).
-- Оно максимально, но не превосходит ни одного члена цепи.
private def alt (x : Nat) : Profile Bool Nat where
  histories t := List.range (if x = 0 then (if t then 1 else 2) else (if t then x+1 else 1))
  distinct _ := List.nodup_range

theorem infiniteBoundary :
    (∀ x, MaximalIn (fun _ => True) (fun a b => Strict (alt a) (alt b)) x ↔ x = 0) ∧
    ¬ Strict (alt 0) (alt 1) := by
  constructor
  · intro x
    constructor
    · intro h
      apply Classical.byContradiction
      intro ne
      apply h.2 (x+1) trivial
      constructor
      · intro t; cases t <;> simp [alt, ne]
      · exact ⟨true, by simp [alt, ne]⟩
    · rintro rfl
      refine ⟨trivial, ?_⟩
      intro y _ h
      by_cases hy : y = 0
      · subst y; obtain ⟨_, t, ht⟩ := h; exact Nat.lt_irrefl _ ht
      · have := h.1 false; simp [alt, hy] at this
  · intro h; have := h.1 true; simp [alt] at this

end Frontier


end DOF
