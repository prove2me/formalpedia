-- Prove2me | solution 1 for Prove2MeKomjathTwoOccurrenceObstruction.closed_counterexample
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T03:51:37.790327+00:00
-- url     : https://prove2.me/submissions/2a5f239e-1d71-4f91-8da3-e1ceed7d954e

import Definitions.hex_d8.hex_a8.Def_Prove2MeKomjathTwoOccurrenceObstruction

namespace M137

def pos (ab : ℕ → ℕ × ℕ) : ℕ → List ℕ
  | 0 => [0]
  | n+1 => Nat.pair (ab n).1 (ab n).2 :: pos ab n

def branch (ab : ℕ → ℕ × ℕ) : Set (List ℕ) :=
  {u | u = [] ∨ u = [0] ∨ ∃ m, u = (ab m).1 :: pos ab m ∨ u = (ab m).2 :: pos ab m}

def fan (s : List ℕ) : Set (List ℕ) := {u | ∃ i, u = i :: s}

def G : Set (Set (List ℕ)) :=
  {A | (∃ s, s ≠ [] ∧ A = fan s) ∨ ∃ ab : ℕ → ℕ × ℕ, (∀ m, (ab m).1 < (ab m).2) ∧ A = branch ab}

lemma pos_length (ab : ℕ → ℕ × ℕ) : ∀ n, (pos ab n).length = n + 1
  | 0 => rfl
  | n+1 => by simp [pos, pos_length ab n]

lemma pos_ne_nil (ab : ℕ → ℕ × ℕ) (n : ℕ) : pos ab n ≠ [] := by
  intro h; have := pos_length ab n; rw [h] at this; simp at this

lemma pos_eq_len {ab ab' : ℕ → ℕ × ℕ} {m m' : ℕ} (h : pos ab m = pos ab' m') : m = m' := by
  have := congrArg List.length h; rw [pos_length, pos_length] at this; omega

lemma pos_eq_imp (ab ab' : ℕ → ℕ × ℕ) : ∀ n, pos ab n = pos ab' n → ∀ j < n, ab j = ab' j
  | 0 => fun _ j hj => absurd hj (Nat.not_lt_zero _)
  | n+1 => by
    intro h j hj
    simp only [pos, List.cons.injEq] at h
    obtain ⟨h1, h2⟩ := h
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | hj
    · exact pos_eq_imp ab ab' n h2 j hj
    · subst hj
      have := Nat.pair_eq_pair.1 h1
      exact Prod.ext this.1 this.2

lemma mem_branch_cons {ab : ℕ → ℕ × ℕ} {i : ℕ} {s : List ℕ} (h : i :: s ∈ branch ab) (hs : s ≠ []) :
    ∃ m, s = pos ab m ∧ (i = (ab m).1 ∨ i = (ab m).2) := by
  rcases h with h | h | ⟨m, h | h⟩
  · simp at h
  · simp at h; exact absurd h.2 hs
  · simp at h; exact ⟨m, h.2, Or.inl h.1⟩
  · simp at h; exact ⟨m, h.2, Or.inr h.1⟩

lemma mem_branch_child {ab : ℕ → ℕ × ℕ} {i m : ℕ} :
    i :: pos ab m ∈ branch ab ↔ (i = (ab m).1 ∨ i = (ab m).2) := by
  constructor
  · intro h
    obtain ⟨m', h1, h2⟩ := mem_branch_cons h (pos_ne_nil ab m)
    have := pos_eq_len h1; subst this; exact h2
  · rintro (h | h) <;> subst h
    · exact Or.inr (Or.inr ⟨m, Or.inl rfl⟩)
    · exact Or.inr (Or.inr ⟨m, Or.inr rfl⟩)

lemma nil_mem_branch (ab) : ([] : List ℕ) ∈ branch ab := Or.inl rfl
lemma zero_mem_branch (ab) : [0] ∈ branch ab := Or.inr (Or.inl rfl)

lemma fan_infinite (s : List ℕ) : (fan s).Infinite := by
  have : fan s = Set.range (fun i : ℕ => i :: s) := by
    ext u; simp [fan, eq_comm]
  rw [this]; exact Set.infinite_range_of_injective (fun a b h => by simpa using h)

lemma branch_infinite (ab : ℕ → ℕ × ℕ) : (branch ab).Infinite := by
  have hinj : Function.Injective (fun m => (ab m).1 :: pos ab m) := by
    intro a b h; simp only [List.cons.injEq] at h; exact pos_eq_len h.2
  refine Set.Infinite.mono ?_ (Set.infinite_range_of_injective hinj)
  rintro u ⟨m, rfl⟩; exact Or.inr (Or.inr ⟨m, Or.inl rfl⟩)

lemma G_infinite {A} (h : A ∈ G) : A.Infinite := by
  rcases h with ⟨s, _, rfl⟩ | ⟨ab, _, rfl⟩
  · exact fan_infinite s
  · exact branch_infinite ab

lemma fan_fan {s t : List ℕ} (h : s ≠ t) : fan s ∩ fan t = ∅ := by
  ext u; simp only [fan, Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨⟨i, rfl⟩, ⟨j, hj⟩⟩; simp at hj; exact h hj.2

lemma fan_branch {s : List ℕ} (hs : s ≠ []) (ab : ℕ → ℕ × ℕ) (hab : ∀ m, (ab m).1 < (ab m).2) :
    (fan s ∩ branch ab).Finite ∧ (fan s ∩ branch ab).ncard ≠ 1 := by
  by_cases hm : ∃ m, s = pos ab m
  · obtain ⟨m, rfl⟩ := hm
    have : fan (pos ab m) ∩ branch ab = {(ab m).1 :: pos ab m, (ab m).2 :: pos ab m} := by
      ext u; constructor
      · rintro ⟨⟨i, rfl⟩, h2⟩
        rcases mem_branch_child.1 h2 with h | h <;> subst h <;> simp
      · intro h
        rcases h with rfl | h
        · exact ⟨⟨_, rfl⟩, mem_branch_child.2 (Or.inl rfl)⟩
        · rw [Set.mem_singleton_iff] at h; subst h
          exact ⟨⟨_, rfl⟩, mem_branch_child.2 (Or.inr rfl)⟩
    rw [this]
    refine ⟨Set.toFinite _, ?_⟩
    rw [Set.ncard_pair]; · omega
    have := hab m; intro h; simp at h; omega
  · have : fan s ∩ branch ab = ∅ := by
      ext u; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
      rintro ⟨⟨i, rfl⟩, h2⟩
      obtain ⟨m, h1, _⟩ := mem_branch_cons h2 hs
      exact hm ⟨m, h1⟩
    rw [this]; simp

lemma branch_branch {ab ab' : ℕ → ℕ × ℕ} (h : ab ≠ ab') :
    (branch ab ∩ branch ab').Finite ∧ (branch ab ∩ branch ab').ncard ≠ 1 := by
  obtain ⟨k, hk⟩ : ∃ k, ab k ≠ ab' k := by
    by_contra hc; push_neg at hc; exact h (funext hc)
  have hfin : (branch ab ∩ branch ab').Finite := by
    let S : Finset (List ℕ) := {[], [0]} ∪
      (Finset.range (k+1)).biUnion (fun m => {(ab m).1 :: pos ab m, (ab m).2 :: pos ab m})
    refine S.finite_toSet.subset ?_
    rintro u ⟨h1, h2⟩
    simp only [S, Finset.coe_union, Finset.coe_biUnion, Finset.coe_range, Set.mem_union,
      Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff,
      Set.mem_iUnion, Set.mem_Iio, exists_prop]
    rcases h1 with h1 | h1 | ⟨m, h1⟩
    · exact Or.inl (Or.inl h1)
    · exact Or.inl (Or.inr h1)
    right
    refine ⟨m, ?_, h1⟩
    have hu : ∃ x, u = x :: pos ab m := by rcases h1 with h1 | h1 <;> exact ⟨_, h1⟩
    obtain ⟨x, rfl⟩ := hu
    obtain ⟨m', h3, _⟩ := mem_branch_cons h2 (pos_ne_nil ab m)
    have := pos_eq_len h3; subst this
    by_contra hlt
    exact hk (pos_eq_imp ab ab' m h3 k (by omega))
  refine ⟨hfin, ?_⟩
  have hsub : ({[], [0]} : Set (List ℕ)) ⊆ branch ab ∩ branch ab' := by
    intro u hu; rcases hu with rfl | hu
    · exact ⟨nil_mem_branch _, nil_mem_branch _⟩
    · rw [Set.mem_singleton_iff] at hu; subst hu; exact ⟨zero_mem_branch _, zero_mem_branch _⟩
  have := Set.ncard_le_ncard hsub hfin
  rw [Set.ncard_pair (by simp)] at this; omega

lemma G_inter {A B} (hA : A ∈ G) (hB : B ∈ G) (hne : A ≠ B) : (A ∩ B).Finite ∧ (A ∩ B).ncard ≠ 1 := by
  rcases hA with ⟨s, hs, rfl⟩ | ⟨ab, hab, rfl⟩ <;> rcases hB with ⟨t, ht, rfl⟩ | ⟨ab', hab', rfl⟩
  · have : s ≠ t := fun h => hne (h ▸ rfl)
    rw [fan_fan this]; simp
  · exact fan_branch hs ab' hab'
  · rw [Set.inter_comm]; exact fan_branch ht ab hab
  · exact branch_branch (fun h => hne (h ▸ rfl))


def act (y : List ℕ → Bool) : List ℕ → Prop
  | [] => False
  | [a] => a = 0
  | q :: b :: s => act y (b :: s) ∧ (Nat.unpair q).1 < (Nat.unpair q).2 ∧
       y ((Nat.unpair q).1 :: b :: s) = true ∧ y ((Nat.unpair q).2 :: b :: s) = true

lemma act_cons {y : List ℕ → Bool} {q : ℕ} {s : List ℕ} (hs : s ≠ []) :
    act y (q :: s) ↔ act y s ∧ (Nat.unpair q).1 < (Nat.unpair q).2 ∧
       y ((Nat.unpair q).1 :: s) = true ∧ y ((Nat.unpair q).2 :: s) = true := by
  cases s with
  | nil => exact absurd rfl hs
  | cons b s => exact Iff.rfl

lemma act_ne_nil {y : List ℕ → Bool} {s : List ℕ} (h : act y s) : s ≠ [] := by
  rintro rfl; exact h

def Cb (y : List ℕ → Bool) : Prop :=
  y [] = true ∧ y [0] = true ∧ (∀ u, y u = true → u = [] ∨ u = [0] ∨ act y u.tail) ∧
  (∀ s i j k, i ≠ j → j ≠ k → i ≠ k → ¬ (y (i::s) = true ∧ y (j::s) = true ∧ y (k::s) = true)) ∧
  (∀ s q q', act y (q::s) → act y (q'::s) → q = q')

def Cf (y : List ℕ → Bool) : Prop :=
  (∀ u v, y u = true → y v = true → u ≠ [] ∧ u.tail ≠ [] ∧ u.tail = v.tail) ∧
  (∀ i j s, y (i :: s) = true → y (j :: s) = true)

/-! branch → Cb -/
section
variable {ab : ℕ → ℕ × ℕ} {y : List ℕ → Bool}

lemma act_branch (hab : ∀ m, (ab m).1 < (ab m).2) (hy : ∀ u, y u = true ↔ u ∈ branch ab) :
    ∀ s, act y s ↔ ∃ m, s = pos ab m := by
  intro s
  constructor
  · induction s with
    | nil => intro h; exact h.elim
    | cons q s ih =>
      cases s with
      | nil => intro h; exact ⟨0, by simp [act] at h; simp [h, pos]⟩
      | cons b s =>
        intro h
        obtain ⟨h1, h2, h3, h4⟩ := h
        obtain ⟨m, hm⟩ := ih h1
        rw [hm] at h3 h4 ⊢
        have e3 := mem_branch_child.1 ((hy _).1 h3)
        have e4 := mem_branch_child.1 ((hy _).1 h4)
        have hm' := hab m
        have hx : (Nat.unpair q).1 = (ab m).1 ∧ (Nat.unpair q).2 = (ab m).2 := by omega
        refine ⟨m+1, ?_⟩
        simp only [pos, List.cons.injEq, and_true]
        rw [← hx.1, ← hx.2, Nat.pair_unpair]
  · rintro ⟨m, rfl⟩
    induction m with
    | zero => show (0:ℕ) = 0; rfl
    | succ m ih =>
      show act y (Nat.pair (ab m).1 (ab m).2 :: pos ab m)
      rw [act_cons (pos_ne_nil ab m), Nat.unpair_pair]
      exact ⟨ih, hab m, (hy _).2 (mem_branch_child.2 (Or.inl rfl)),
        (hy _).2 (mem_branch_child.2 (Or.inr rfl))⟩

lemma branch_Cb (hab : ∀ m, (ab m).1 < (ab m).2) (hy : ∀ u, y u = true ↔ u ∈ branch ab) :
    Cb y := by
  have hact := act_branch hab hy
  refine ⟨(hy _).2 (nil_mem_branch _), (hy _).2 (zero_mem_branch _), ?_, ?_, ?_⟩
  · intro u hu
    rcases (hy u).1 hu with h | h | ⟨m, h | h⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    all_goals exact Or.inr (Or.inr ((hact _).2 ⟨m, by rw [h]; rfl⟩))
  · intro s i j k hij hjk hik ⟨h1, h2, h3⟩
    rw [hy] at h1 h2 h3
    by_cases hs : s = []
    · subst hs
      have key : ∀ x, [x] ∈ branch ab → x = 0 := by
        intro x hx
        rcases hx with hx | hx | ⟨m, hx | hx⟩
        · simp at hx
        · simpa using hx
        all_goals (simp at hx; exact absurd hx.2 (pos_ne_nil ab m))
      have := key i h1; have := key j h2; omega
    · obtain ⟨m1, e1, d1⟩ := mem_branch_cons h1 hs
      obtain ⟨m2, e2, d2⟩ := mem_branch_cons h2 hs
      obtain ⟨m3, e3, d3⟩ := mem_branch_cons h3 hs
      have := pos_eq_len (e1.symm.trans e2); subst this
      have := pos_eq_len (e1.symm.trans e3); subst this
      omega
  · intro s q q' h1 h2
    obtain ⟨m, hm⟩ := (hact _).1 h1
    obtain ⟨m', hm'⟩ := (hact _).1 h2
    have : m = m' := by
      have := congrArg List.length hm; have := congrArg List.length hm'
      simp [pos_length] at *; omega
    subst this
    have := hm.trans hm'.symm
    simpa using this

end

/-! fan ↔ Cf -/
lemma fan_Cf {s : List ℕ} (hs : s ≠ []) {y : List ℕ → Bool} (hy : ∀ u, y u = true ↔ u ∈ fan s) :
    Cf y := by
  refine ⟨?_, ?_⟩
  · intro u v hu hv
    obtain ⟨i, rfl⟩ := (hy _).1 hu
    obtain ⟨j, rfl⟩ := (hy _).1 hv
    simp [hs]
  · intro i j t h
    obtain ⟨k, hk⟩ := (hy _).1 h
    simp at hk; rw [hk.2]; exact (hy _).2 ⟨j, rfl⟩

lemma Cf_fan {y : List ℕ → Bool} (hC : Cf y) (hne : {u | y u = true}.Nonempty) :
    ∃ s, s ≠ [] ∧ {u | y u = true} = fan s := by
  obtain ⟨u, hu⟩ := hne
  obtain ⟨h1, h2, _⟩ := hC.1 u u hu hu
  refine ⟨u.tail, h2, ?_⟩
  ext v; constructor
  · intro hv
    obtain ⟨hv1, _, _⟩ := hC.1 v u hv hu
    have e := (hC.1 u v hu hv).2.2
    refine ⟨v.head hv1, ?_⟩
    rw [e]; exact (List.cons_head_tail hv1).symm
  · rintro ⟨j, rfl⟩
    have : u = u.head h1 :: u.tail := (List.cons_head_tail h1).symm
    exact hC.2 (u.head h1) j _ (this ▸ hu)


/-! Cb + infinite → branch -/
open Classical in
noncomputable def P (y : List ℕ → Bool) : ℕ → List ℕ
  | 0 => [0]
  | n+1 => if h : ∃ q, act y (q :: P y n) then h.choose :: P y n else [1]

open Classical in
lemma P_succ (y : List ℕ → Bool) (n : ℕ) :
    P y (n+1) = if h : ∃ q, act y (q :: P y n) then h.choose :: P y n else [1] := rfl

lemma P_ne_nil (y : List ℕ → Bool) : ∀ n, P y n ≠ []
  | 0 => by simp [P]
  | n+1 => by rw [P_succ]; split_ifs <;> simp

lemma act_tail {y : List ℕ → Bool} {q : ℕ} {s : List ℕ} (h : act y (q :: s)) (hs : s ≠ []) :
    act y s := ((act_cons hs).1 h).1

lemma act_P_succ {y : List ℕ → Bool} {n : ℕ} (h : act y (P y (n+1))) :
    ∃ h' : ∃ q, act y (q :: P y n), P y (n+1) = h'.choose :: P y n := by
  rw [P_succ] at h ⊢
  split_ifs at h ⊢ with h'
  · exact ⟨h', rfl⟩
  · exact absurd h (by simp [act])

lemma act_P_down {y : List ℕ → Bool} {n : ℕ} (h : act y (P y (n+1))) : act y (P y n) := by
  obtain ⟨h', e⟩ := act_P_succ h
  rw [e] at h; exact act_tail h (P_ne_nil y n)

lemma act_P_le {y : List ℕ → Bool} {n : ℕ} : ∀ m, act y (P y (n + m)) → act y (P y n)
  | 0, h => h
  | m+1, h => act_P_le m (act_P_down h)

lemma act_uniq {y : List ℕ → Bool} (hC : Cb y) : ∀ n s, act y s → s.length = n + 1 → s = P y n
  | 0, s, h, hl => by
    match s, hl with
    | [a], _ => simp [act] at h; simp [h, P]
  | n+1, s, h, hl => by
    match s, hl with
    | q :: s', hl =>
      simp at hl
      have hs' : s' ≠ [] := by rintro rfl; simp at hl
      have e := act_uniq hC n s' (act_tail h hs') hl
      subst e
      have hex : ∃ q, act y (q :: P y n) := ⟨q, h⟩
      have : P y (n+1) = hex.choose :: P y n := by
        rw [P_succ, dif_pos hex]
      rw [this, hC.2.2.2.2 _ q _ h hex.choose_spec]

lemma fin3 (S : Set ℕ) (h : ∀ i j k, i ∈ S → j ∈ S → k ∈ S → i ≠ j → j ≠ k → i ≠ k → False) :
    S.Finite := by
  by_contra hinf
  obtain ⟨i, hi, -⟩ := Set.Infinite.exists_notMem_finset hinf ∅
  obtain ⟨j, hj, hj'⟩ := Set.Infinite.exists_notMem_finset hinf {i}
  obtain ⟨k, hk, hk'⟩ := Set.Infinite.exists_notMem_finset hinf {i, j}
  simp at hj' hk'
  exact h i j k hi hj hk (Ne.symm hj') (Ne.symm hk'.2) (Ne.symm hk'.1)

lemma Cb_all {y : List ℕ → Bool} (hC : Cb y) (hinf : {u | y u = true}.Infinite) :
    ∀ n, ∃ q, act y (q :: P y n) := by
  by_contra hc
  push Not at hc
  obtain ⟨n0, hn0⟩ := hc
  apply hinf
  have hsub : {u | y u = true} ⊆ {[], [0]} ∪
      ⋃ m ∈ {m : ℕ | m ≤ n0}, (fun i => i :: P y m) '' {i | y (i :: P y m) = true} := by
    intro u hu
    rcases hC.2.2.1 u hu with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    right
    cases u with
    | nil => exact absurd h (by simp [act])
    | cons i s =>
      simp only [List.tail_cons] at h
      obtain ⟨m, hm⟩ : ∃ m, s.length = m + 1 := by
        cases s with
        | nil => exact absurd h (by simp [act])
        | cons _ s => exact ⟨s.length, rfl⟩
      have e := act_uniq hC m s h hm
      subst e
      simp only [Set.mem_iUnion, Set.mem_image, Set.mem_setOf_eq]
      refine ⟨m, ?_, i, hu, rfl⟩
      by_contra hlt
      have h2 := act_P_le (n := n0 + 1) (m - (n0 + 1)) (by rw [show n0 + 1 + (m - (n0+1)) = m by omega]; exact h)
      obtain ⟨h', _⟩ := act_P_succ h2
      obtain ⟨q, hq⟩ := h'
      exact hn0 q hq
  refine Set.Finite.subset (Set.Finite.union (Set.toFinite _) ?_) hsub
  refine Set.Finite.biUnion (Set.finite_le_nat n0) fun m _ => Set.Finite.image _ ?_
  refine fin3 _ fun i j k hi hj hk hij hjk hik => hC.2.2.2.1 _ i j k hij hjk hik ⟨hi, hj, hk⟩

lemma Cb_branch {y : List ℕ → Bool} (hC : Cb y) (hinf : {u | y u = true}.Infinite) :
    ∃ ab : ℕ → ℕ × ℕ, (∀ m, (ab m).1 < (ab m).2) ∧ {u | y u = true} = branch ab := by
  have hall := Cb_all hC hinf
  let ab : ℕ → ℕ × ℕ := fun n => Nat.unpair (hall n).choose
  have hP : ∀ n, P y (n+1) = (hall n).choose :: P y n := by
    intro n
    rw [P_succ, dif_pos (hall n)]
  have hpos : ∀ n, pos ab n = P y n := by
    intro n; induction n with
    | zero => rfl
    | succ n ih => rw [hP, pos, ih]; simp [ab]
  have hspec : ∀ n, (ab n).1 < (ab n).2 ∧ y ((ab n).1 :: P y n) = true ∧
      y ((ab n).2 :: P y n) = true := by
    intro n
    have := (act_cons (P_ne_nil y n)).1 (hall n).choose_spec
    exact this.2
  refine ⟨ab, fun m => (hspec m).1, ?_⟩
  ext u; constructor
  · intro hu
    rcases hC.2.2.1 u hu with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    cases u with
    | nil => exact absurd h (by simp [act])
    | cons i s =>
      simp only [List.tail_cons] at h
      obtain ⟨m, hm⟩ : ∃ m, s.length = m + 1 := by
        cases s with
        | nil => exact absurd h (by simp [act])
        | cons _ s => exact ⟨s.length, rfl⟩
      have e := act_uniq hC m s h hm
      subst e
      rw [← hpos]
      apply mem_branch_child.2
      by_contra hne; push Not at hne
      have hs := hspec m
      refine hC.2.2.2.1 (P y m) i (ab m).1 (ab m).2 hne.1 (ne_of_lt hs.1) hne.2 ⟨hu, hs.2.1, hs.2.2⟩
  · intro hu
    rcases hu with rfl | rfl | ⟨m, rfl | rfl⟩
    · exact hC.1
    · exact hC.2.1
    · show y _ = true; rw [hpos]; exact (hspec m).2.1
    · show y _ = true; rw [hpos]; exact (hspec m).2.2


/-! closedness -/
section clopen
variable {X : Type*} [TopologicalSpace X]

lemma clopen_const (p : Prop) : IsClopen {_x : X | p} := by
  by_cases h : p <;> simp [h, isClopen_univ, isClopen_empty]

lemma clopen_and {A B : X → Prop} (ha : IsClopen {x | A x}) (hb : IsClopen {x | B x}) :
    IsClopen {x | A x ∧ B x} := ha.inter hb

lemma clopen_or {A B : X → Prop} (ha : IsClopen {x | A x}) (hb : IsClopen {x | B x}) :
    IsClopen {x | A x ∨ B x} := ha.union hb

lemma clopen_not {A : X → Prop} (ha : IsClopen {x | A x}) : IsClopen {x | ¬ A x} := ha.compl

lemma clopen_imp {A B : X → Prop} (ha : IsClopen {x | A x}) (hb : IsClopen {x | B x}) :
    IsClopen {x | A x → B x} := by
  have : {x | A x → B x} = {x | ¬ A x ∨ B x} := by ext x; simp [imp_iff_not_or]
  rw [this]; exact clopen_or (clopen_not ha) hb

lemma closed_forall {ι : Type*} {A : ι → X → Prop} (h : ∀ i, IsClosed {x | A i x}) :
    IsClosed {x | ∀ i, A i x} := by
  rw [Set.setOf_forall]; exact isClosed_iInter h

end clopen

lemma clopen_eval (l : List ℕ) : IsClopen {y : List ℕ → Bool | y l = true} :=
  (isClopen_discrete {true}).preimage (continuous_apply l)

lemma clopen_act : ∀ s : List ℕ, IsClopen {y : List ℕ → Bool | act y s}
  | [] => by simp [act]; exact isClopen_empty
  | [a] => clopen_const _
  | q :: b :: s => clopen_and (clopen_act (b :: s)) (clopen_and (clopen_const _)
      (clopen_and (clopen_eval _) (clopen_eval _)))

lemma closed_C : IsClosed {y : List ℕ → Bool | Cb y ∨ Cf y} := by
  refine IsClosed.union ?_ ?_
  · refine IsClosed.inter (clopen_eval _).isClosed (IsClosed.inter (clopen_eval _).isClosed
      (IsClosed.inter ?_ (IsClosed.inter ?_ ?_)))
    · exact closed_forall fun u => (clopen_imp (clopen_eval u) (clopen_or (clopen_const _)
        (clopen_or (clopen_const _) (clopen_act _)))).isClosed
    · exact closed_forall fun s => closed_forall fun i => closed_forall fun j => closed_forall
        fun k => (clopen_imp (clopen_const _) (clopen_imp (clopen_const _) (clopen_imp
          (clopen_const _) (clopen_not (clopen_and (clopen_eval _) (clopen_and (clopen_eval _)
            (clopen_eval _))))))).isClosed
    · exact closed_forall fun s => closed_forall fun q => closed_forall fun q' =>
        (clopen_imp (clopen_act _) (clopen_imp (clopen_act _) (clopen_const _))).isClosed
  · refine IsClosed.inter ?_ ?_
    · exact closed_forall fun u => closed_forall fun v => (clopen_imp (clopen_eval u)
        (clopen_imp (clopen_eval v) (clopen_const _))).isClosed
    · exact closed_forall fun i => closed_forall fun j => closed_forall fun s =>
        (clopen_imp (clopen_eval _) (clopen_eval _)).isClosed

lemma G_iff_C (y : List ℕ → Bool) (hinf : {u | y u = true}.Infinite) :
    {u | y u = true} ∈ G ↔ (Cb y ∨ Cf y) := by
  constructor
  · rintro (⟨s, hs, h⟩ | ⟨ab, hab, h⟩)
    · exact Or.inr (fan_Cf hs (fun u => by rw [← h]; rfl))
    · exact Or.inl (branch_Cb hab (fun u => by rw [← h]; rfl))
  · rintro (h | h)
    · obtain ⟨ab, hab, e⟩ := Cb_branch h hinf
      exact Or.inr ⟨ab, hab, e⟩
    · exact Or.inl (Cf_fan h hinf.nonempty)

/-! colorings -/
def col : List ℕ → Bool
  | [] => true
  | i :: _ => decide (i % 2 = 1)

lemma col_ok : ∀ A ∈ G, ∀ b : Bool, ∃ u ∈ A, col u = b := by
  rintro A (⟨s, hs, rfl⟩ | ⟨ab, hab, rfl⟩) b
  · cases b
    · exact ⟨0 :: s, ⟨0, rfl⟩, by simp [col]⟩
    · exact ⟨1 :: s, ⟨1, rfl⟩, by simp [col]⟩
  · cases b
    · exact ⟨[0], zero_mem_branch _, by simp [col]⟩
    · exact ⟨[], nil_mem_branch _, rfl⟩

lemma two_occ_false (d : List ℕ → Bool)
    (h : ∀ A ∈ G, ∀ b : Bool, ∃ u ∈ A, ∃ v ∈ A, u ≠ v ∧ d u = b ∧ d v = b) : False := by
  classical
  set b := d [] with hb
  have hfan : ∀ s : List ℕ, s ≠ [] → ∃ p : ℕ × ℕ, p.1 < p.2 ∧ d (p.1 :: s) = b ∧ d (p.2 :: s) = b := by
    intro s hs
    obtain ⟨u, ⟨i, rfl⟩, v, ⟨j, rfl⟩, hne, h1, h2⟩ := h (fan s) (Or.inl ⟨s, hs, rfl⟩) b
    have hij : i ≠ j := fun e => hne (by rw [e])
    rcases lt_or_gt_of_ne hij with hl | hl
    · exact ⟨(i, j), hl, h1, h2⟩
    · exact ⟨(j, i), hl, h2, h1⟩
  let pick : List ℕ → ℕ × ℕ := fun s => if hs : s ≠ [] then (hfan s hs).choose else (0, 1)
  let Q : ℕ → List ℕ := fun n => Nat.rec [0] (fun n q => Nat.pair (pick q).1 (pick q).2 :: q) n
  let ab : ℕ → ℕ × ℕ := fun n => pick (Q n)
  have hpos : ∀ n, pos ab n = Q n := by
    intro n; induction n with
    | zero => rfl
    | succ n ih => simp only [pos, ih]; rfl
  have hspec : ∀ n, (ab n).1 < (ab n).2 ∧ d ((ab n).1 :: pos ab n) = b ∧ d ((ab n).2 :: pos ab n) = b := by
    intro n
    have hs : Q n ≠ [] := hpos n ▸ pos_ne_nil ab n
    have : ab n = (hfan (Q n) hs).choose := by simp only [ab, pick, dif_pos hs]
    rw [this, hpos]; exact (hfan (Q n) hs).choose_spec
  obtain ⟨u, hu, v, hv, hne, h1, h2⟩ := h (branch ab) (Or.inr ⟨ab, fun n => (hspec n).1, rfl⟩) (!b)
  have key : ∀ w ∈ branch ab, d w = !b → w = [0] := by
    intro w hw hd
    rcases hw with rfl | rfl | ⟨m, rfl | rfl⟩
    · rw [← hb] at hd; cases b <;> simp at hd
    · rfl
    · rw [(hspec m).2.1] at hd; cases b <;> simp at hd
    · rw [(hspec m).2.2] at hd; cases b <;> simp at hd
  exact hne ((key u hu h1).trans (key v hv h2).symm)

end M137

open Prove2MeKomjathTwoOccurrenceObstruction

open scoped BigOperators

theorem solution :
    ∃ F : Set (Set ℕ), (∀ E ∈ F, E.Infinite) ∧
      (∀ E ∈ F, ∀ D ∈ F, E ≠ D → (E∩D).Finite ∧ Set.ncard (E∩D) ≠ 1) ∧
      ClosedOnInfinite F ∧
      (∃ c : ℕ → Bool, ∀ E ∈ F, ∀ b : Bool, ∃ x ∈ E, c x=b) ∧
      ¬ ∃ c : ℕ → Bool, ∀ E ∈ F, ∀ b : Bool,
        ∃ x ∈ E, ∃ y ∈ E, x ≠ y ∧ c x=b ∧ c y=b := by
  let e : List ℕ ≃ ℕ := Denumerable.eqv (List ℕ)
  refine ⟨{E | e ⁻¹' E ∈ M137.G}, ?_, ?_, ?_, ?_, ?_⟩
  · intro E hE hfin
    exact M137.G_infinite hE (hfin.preimage e.injective.injOn)
  · intro E hE D hD hne
    have hne' : e ⁻¹' E ≠ e ⁻¹' D := fun h => hne (Set.preimage_injective.2 e.surjective h)
    obtain ⟨h1, h2⟩ := M137.G_inter hE hD hne'
    rw [← Set.preimage_inter] at h1 h2
    refine ⟨?_, ?_⟩
    · rw [← Set.image_preimage_eq (E ∩ D) e.surjective]; exact h1.image _
    · rwa [Set.ncard_preimage_of_injective_subset_range e.injective (by simp)] at h2
  · unfold ClosedOnInfinite
    have : {x : InfiniteSetCode | support x.val ∈ {E | e ⁻¹' E ∈ M137.G}} =
        Subtype.val ⁻¹' ((fun y : ℕ → Bool => fun u => y (e u)) ⁻¹'
          {y : List ℕ → Bool | M137.Cb y ∨ M137.Cf y}) := by
      ext x
      have hinf : {u | x.val (e u) = true}.Infinite := by
        intro hfin
        apply x.property
        have : support x.val = e '' {u | x.val (e u) = true} := by
          rw [← Set.image_preimage_eq (support x.val) e.surjective]; rfl
        rw [this]; exact hfin.image _
      exact M137.G_iff_C _ hinf
    rw [this]
    exact (M137.closed_C.preimage (continuous_pi fun u => continuous_apply (e u))).preimage
      continuous_subtype_val
  · refine ⟨fun n => M137.col (e.symm n), ?_⟩
    intro E hE b
    obtain ⟨u, hu, hc⟩ := M137.col_ok _ hE b
    exact ⟨e u, hu, by simpa using hc⟩
  · rintro ⟨c, hc⟩
    apply M137.two_occ_false (fun u => c (e u))
    intro A hA b
    have hE : e.symm ⁻¹' A ∈ {E | e ⁻¹' E ∈ M137.G} := by
      show e ⁻¹' (e.symm ⁻¹' A) ∈ M137.G
      rwa [← Set.preimage_comp, show e.symm ∘ e = id from funext e.symm_apply_apply,
        Set.preimage_id]
    obtain ⟨x, hx, y, hy, hxy, h1, h2⟩ := hc _ hE b
    refine ⟨e.symm x, hx, e.symm y, hy, fun h => hxy (e.symm.injective h), ?_, ?_⟩ <;> simpa
