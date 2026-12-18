-- Prove2me | solution 1 for DistPrefMarket.theorem_4
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T05:04:55.567572+00:00
-- url     : https://prove2.me/submissions/17038a5b-84b4-427f-8752-09f0308ea632

import Definitions.hex_cd.hex_de.Def_DistPrefMarket_SchoolModel
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.deprecated false
namespace DistPrefMarket
variable {Student : Type*} [Fintype Student] [DecidableEq Student]
section Frontier
variable (M : SchoolModel Student)
lemma strictPref_irrefl (A : Finset Student) : ¬ StrictPref M A A := fun h => h.2 h.1
lemma strictPref_trans {A B C : Finset Student} (h1 : StrictPref M A B) (h2 : StrictPref M B C) :
    StrictPref M A C :=
  ⟨M.pref_trans h1.1 h2.1, fun h => h1.2 (M.pref_trans h2.1 h)⟩
lemma strictPref_of_pref_strict {A B C : Finset Student} (h1 : M.pref A B) (h2 : StrictPref M B C) :
    StrictPref M A C :=
  ⟨M.pref_trans h1 h2.1, fun h => h2.2 (M.pref_trans h h1)⟩
lemma strictPref_of_strict_pref {A B C : Finset Student} (h1 : StrictPref M A B) (h2 : M.pref B C) :
    StrictPref M A C :=
  ⟨M.pref_trans h1.1 h2, fun h => h1.2 (M.pref_trans h2 h)⟩
variable {M}
lemma frontier_subset {A X : Finset Student} (h : X ∈ frontier M A) : X ⊆ A := h.1.1
lemma frontier_card {A X : Finset Student} (h : X ∈ frontier M A) : X.card = min M.q A.card :=
  h.1.2
lemma frontier_nw {A X : Finset Student} (h : X ∈ frontier M A) : X ∈ nonwastefulSets M A := h.1
lemma frontier_not_dom {A X C : Finset Student} (h : X ∈ frontier M A)
    (hC : C ∈ nonwastefulSets M A) : ¬ StrictPref M C X := fun h' => h.2 ⟨C, hC, h'⟩
lemma nw_card_le_q {A X : Finset Student} (h : X ∈ nonwastefulSets M A) : X.card ≤ M.q := by
  rw [h.2]; exact min_le_left _ _
lemma exists_frontier_above (A C : Finset Student) (hC : C ∈ nonwastefulSets M A) :
    ∃ X, X ∈ frontier M A ∧ M.pref X C := by
  classical
  let r : Finset Student → Finset Student → Prop := fun X Y => StrictPref M X Y
  have : IsTrans (Finset Student) r := ⟨fun a b c h1 h2 => strictPref_trans M h1 h2⟩
  have : IsIrrefl (Finset Student) r := ⟨fun a h => strictPref_irrefl M a h⟩
  have wf : WellFounded r := Finite.wellFounded_of_trans_of_irrefl r
  let S : Set (Finset Student) := {X | X ∈ nonwastefulSets M A ∧ M.pref X C}
  have hS : S.Nonempty := ⟨C, hC, M.pref_refl C⟩
  obtain ⟨X, ⟨hXnw, hXC⟩, hmin⟩ := wf.has_min S hS
  refine ⟨X, ⟨hXnw, ?_⟩, hXC⟩
  rintro ⟨D, hD, hDX⟩
  exact hmin D ⟨hD, M.pref_trans hDX.1 hXC⟩ hDX
lemma nw_nonempty (A : Finset Student) : ∃ C, C ∈ nonwastefulSets M A := by
  obtain ⟨t, ht, htc⟩ := Finset.exists_subset_card_eq (s := A) (n := min M.q A.card)
    (min_le_right _ _)
  exact ⟨t, ht, htc⟩
lemma frontier_nonempty (A : Finset Student) : ∃ X, X ∈ frontier M A := by
  obtain ⟨C, hC⟩ := nw_nonempty (M := M) A
  obtain ⟨X, hX, -⟩ := exists_frontier_above A C hC
  exact ⟨X, hX⟩
lemma mem_frontier_of_pref {A X C : Finset Student} (hX : X ∈ frontier M A)
    (hC : C ∈ nonwastefulSets M A) (hCX : M.pref C X) : C ∈ frontier M A := by
  refine ⟨hC, ?_⟩
  rintro ⟨D, hD, hDC⟩
  exact frontier_not_dom hX hD (strictPref_of_strict_pref M hDC hCX)
lemma nw_eq_self_of_card_le {A C : Finset Student} (hC : C ∈ nonwastefulSets M A)
    (hA : A.card ≤ M.q) : C = A := by
  apply Finset.eq_of_subset_of_card_le hC.1
  rw [hC.2, min_eq_right hA]
lemma nw_card_eq_q {A C : Finset Student} (hC : C ∈ nonwastefulSets M A) (hA : M.q < A.card) :
    C.card = M.q := by
  rw [hC.2, min_eq_left hA.le]
lemma frontier_pref (hub : HasUpperBound M) {A X Y : Finset Student} (hX : X ∈ frontier M A)
    (hY : Y ∈ frontier M A) : M.pref X Y := by
  by_cases hA : A.card ≤ M.q
  · rw [nw_eq_self_of_card_le hX.1 hA, nw_eq_self_of_card_le hY.1 hA]; exact M.pref_refl A
  push Not at hA
  have hXq := nw_card_eq_q hX.1 hA
  have hYq := nw_card_eq_q hY.1 hA
  by_contra hXY
  by_cases hYX : M.pref Y X
  · exact frontier_not_dom hX hY.1 ⟨hYX, hXY⟩
  obtain ⟨C, hC, hC'⟩ := hub X Y hXq hYq ⟨hXY, hYX⟩
  have hCA : C ∈ nonwastefulSets M A := by
    refine ⟨hC.1.trans (Finset.union_subset hX.1.1 hY.1.1), ?_⟩
    rw [hC.2, min_eq_left, min_eq_left hA.le]
    rw [← hXq]; exact Finset.card_le_card Finset.subset_union_left
  rcases hC' with h | h
  · exact frontier_not_dom hX hCA h
  · exact frontier_not_dom hY hCA h
lemma frontier_indiff (hub : HasUpperBound M) {A X Y : Finset Student} (hX : X ∈ frontier M A)
    (hY : Y ∈ frontier M A) : Indifferent M X Y :=
  ⟨frontier_pref hub hX hY, frontier_pref hub hY hX⟩
lemma frontier_pref_nw (hub : HasUpperBound M) {A X C : Finset Student} (hX : X ∈ frontier M A)
    (hC : C ∈ nonwastefulSets M A) : M.pref X C := by
  obtain ⟨Y, hY, hYC⟩ := exists_frontier_above A C hC
  exact M.pref_trans (frontier_pref hub hX hY) hYC
lemma strictPref_of_not_frontier (hub : HasUpperBound M) {A X C : Finset Student}
    (hX : X ∈ frontier M A) (hC : C ∈ nonwastefulSets M A) (hCf : C ∉ frontier M A) :
    StrictPref M X C :=
  ⟨frontier_pref_nw hub hX hC, fun h => hCf (mem_frontier_of_pref hX hC h)⟩
lemma mem_frontier_iff (hub : HasUpperBound M) {A X C : Finset Student} (hX : X ∈ frontier M A) :
    C ∈ frontier M A ↔ C ∈ nonwastefulSets M A ∧ M.pref C X :=
  ⟨fun h => ⟨h.1, frontier_pref hub h hX⟩, fun h => mem_frontier_of_pref hX h.1 h.2⟩
lemma frontier_of_subset {A B X : Finset Student} (hX : X ∈ frontier M A) (hXB : X ⊆ B)
    (hBA : B ⊆ A) : X ∈ frontier M B := by
  have hcard : X.card = min M.q B.card := by
    rw [hX.1.2]
    by_cases hA : A.card ≤ M.q
    · have := nw_eq_self_of_card_le hX.1 hA
      subst this
      rw [Finset.Subset.antisymm hBA hXB]
    · push Not at hA
      rw [min_eq_left hA.le, min_eq_left]
      rw [← nw_card_eq_q hX.1 hA]; exact Finset.card_le_card hXB
  refine ⟨⟨hXB, hcard⟩, ?_⟩
  rintro ⟨C, hC, hCX⟩
  refine frontier_not_dom hX ⟨hC.1.trans hBA, ?_⟩ hCX
  rw [hC.2, ← hcard, hX.1.2]
lemma frontier_card_eq {A X Y : Finset Student} (hX : X ∈ frontier M A) (hY : Y ∈ frontier M A) :
    X.card = Y.card := by rw [hX.1.2, hY.1.2]
lemma frontier_eq_of_card_le {A X : Finset Student} (hX : X ∈ frontier M A) (hA : A.card ≤ M.q) :
    X = A := nw_eq_self_of_card_le hX.1 hA
lemma swap_card {X : Finset Student} {a b : Student} (ha : a ∈ X) (hb : b ∉ X) :
    (insert b (X.erase a)).card = X.card := by
  rw [Finset.card_insert_of_notMem (fun h => hb (Finset.mem_of_mem_erase h)),
    Finset.card_erase_of_mem ha]
  have : 0 < X.card := Finset.card_pos.mpr ⟨a, ha⟩
  omega
lemma swap_nw {A X : Finset Student} (hX : X ∈ nonwastefulSets M A) {a b : Student} (ha : a ∈ X)
    (hb : b ∉ X) (hbA : b ∈ A) : insert b (X.erase a) ∈ nonwastefulSets M A := by
  refine ⟨?_, ?_⟩
  · intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hbA
    · exact hX.1 (Finset.mem_of_mem_erase hx)
  · rw [swap_card ha hb, hX.2]
lemma card_gt_of_frontier_ne {A X Y : Finset Student} (hX : X ∈ frontier M A)
    (hY : Y ∈ frontier M A) (hne : X ≠ Y) : M.q < A.card := by
  by_contra h
  push Not at h
  exact hne ((frontier_eq_of_card_le hX h).trans (frontier_eq_of_card_le hY h).symm)
end Frontier
section Exchange
variable {M : SchoolModel Student}
lemma maximizer_hyp_of_frontier (hub : HasUpperBound M) {A X Y : Finset Student}
    (hX : X ∈ frontier M A) (hY : Y ∈ frontier M A) (hA : M.q < A.card) :
    ∀ C, C ∈ nonwastefulSets M (X ∪ Y) → M.pref X C ∧ M.pref Y C := by
  intro C hC
  have hXq := nw_card_eq_q hX.1 hA
  have hCA : C ∈ nonwastefulSets M A := by
    refine ⟨hC.1.trans (Finset.union_subset hX.1.1 hY.1.1), ?_⟩
    rw [hC.2, min_eq_left, min_eq_left hA.le]
    rw [← hXq]; exact Finset.card_le_card Finset.subset_union_left
  exact ⟨frontier_pref_nw hub hX hCA, frontier_pref_nw hub hY hCA⟩
lemma frontier_max_swap (hub : HasUpperBound M) (hmax : HasMaximizer M) {A X Y : Finset Student}
    (hX : X ∈ frontier M A) (hY : Y ∈ frontier M A) (hne : X ≠ Y) :
    ∃ a ∈ X \ Y, ∃ b ∈ Y \ X, insert b (X.erase a) ∈ frontier M A ∧
      insert a (Y.erase b) ∈ frontier M A := by
  have hA := card_gt_of_frontier_ne hX hY hne
  obtain ⟨a, ha, b, hb, h1, h2⟩ := hmax X Y hne (nw_card_eq_q hX.1 hA) (nw_card_eq_q hY.1 hA)
    (maximizer_hyp_of_frontier hub hX hY hA)
  rw [Finset.mem_sdiff] at ha hb
  refine ⟨a, Finset.mem_sdiff.mpr ha, b, Finset.mem_sdiff.mpr hb, ?_, ?_⟩
  · exact mem_frontier_of_pref hX (swap_nw hX.1 ha.1 hb.2 (hY.1.1 hb.1)) h1.1
  · exact mem_frontier_of_pref hY (swap_nw hY.1 hb.1 ha.2 (hX.1.1 ha.1)) h2.1
lemma exch_left (hub : HasUpperBound M) (hmax : HasMaximizer M) {A : Finset Student} :
    ∀ (n : ℕ) (X Y : Finset Student), (X \ Y).card = n → X ∈ frontier M A → Y ∈ frontier M A →
      ∀ x ∈ X \ Y, ∃ y ∈ Y \ X, insert y (X.erase x) ∈ frontier M A := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro X Y hn hX hY x hx
  have hne : X ≠ Y := by rintro rfl; simp at hx
  obtain ⟨a, ha, b, hb, h1, h2⟩ := frontier_max_swap hub hmax hX hY hne
  rw [Finset.mem_sdiff] at ha hb hx
  by_cases hax : a = x
  · subst hax; exact ⟨b, Finset.mem_sdiff.mpr hb, h1⟩
  set Y' := insert a (Y.erase b) with hY'
  have hx' : x ∈ X \ Y' := by
    rw [Finset.mem_sdiff, hY', Finset.mem_insert, Finset.mem_erase]
    exact ⟨hx.1, by rintro (h | ⟨_, h⟩); exact hax h.symm; exact hx.2 h⟩
  have hsub : X \ Y' ⊆ (X \ Y).erase a := by
    intro z hz
    rw [Finset.mem_sdiff, hY', Finset.mem_insert, Finset.mem_erase] at hz
    rw [Finset.mem_erase, Finset.mem_sdiff]
    refine ⟨fun h => hz.2 (Or.inl h), hz.1, fun h => hz.2 (Or.inr ⟨?_, h⟩)⟩
    rintro rfl; exact hb.2 hz.1
  have hlt : (X \ Y').card < n := by
    have := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_sdiff.mpr ha)] at this
    have : 0 < (X \ Y).card := Finset.card_pos.mpr ⟨a, Finset.mem_sdiff.mpr ha⟩
    omega
  obtain ⟨y, hy, hyF⟩ := ih _ hlt X Y' rfl hX h2 x hx'
  refine ⟨y, ?_, hyF⟩
  rw [Finset.mem_sdiff, hY', Finset.mem_insert, Finset.mem_erase] at hy
  rw [Finset.mem_sdiff]
  rcases hy.1 with h | h
  · exact absurd (h ▸ ha.1) hy.2
  · exact ⟨h.2, hy.2⟩
lemma exch_right (hub : HasUpperBound M) (hmax : HasMaximizer M) {A : Finset Student} :
    ∀ (n : ℕ) (X Y : Finset Student), (X \ Y).card = n → X ∈ frontier M A → Y ∈ frontier M A →
      ∀ x ∈ X \ Y, ∃ y ∈ Y \ X, insert x (Y.erase y) ∈ frontier M A := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro X Y hn hX hY x hx
  have hne : X ≠ Y := by rintro rfl; simp at hx
  obtain ⟨a, ha, b, hb, h1, h2⟩ := frontier_max_swap hub hmax hX hY hne
  rw [Finset.mem_sdiff] at ha hb hx
  by_cases hax : a = x
  · subst hax; exact ⟨b, Finset.mem_sdiff.mpr hb, h2⟩
  set X' := insert b (X.erase a) with hX'
  have hx' : x ∈ X' \ Y := by
    rw [Finset.mem_sdiff, hX', Finset.mem_insert, Finset.mem_erase]
    exact ⟨Or.inr ⟨fun h => hax h.symm, hx.1⟩, hx.2⟩
  have hsub : X' \ Y ⊆ (X \ Y).erase a := by
    intro z hz
    rw [Finset.mem_sdiff, hX', Finset.mem_insert, Finset.mem_erase] at hz
    rw [Finset.mem_erase, Finset.mem_sdiff]
    rcases hz.1 with h | h
    · exact absurd (h ▸ hb.1) hz.2
    · exact ⟨h.1, h.2, hz.2⟩
  have hlt : (X' \ Y).card < n := by
    have := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_sdiff.mpr ha)] at this
    have : 0 < (X \ Y).card := Finset.card_pos.mpr ⟨a, Finset.mem_sdiff.mpr ha⟩
    omega
  obtain ⟨y, hy, hyF⟩ := ih _ hlt X' Y rfl h1 hY x hx'
  refine ⟨y, ?_, hyF⟩
  rw [Finset.mem_sdiff, hX', Finset.mem_insert, Finset.mem_erase] at hy
  rw [Finset.mem_sdiff]
  refine ⟨hy.1, fun hyX => hy.2 (Or.inr ⟨?_, hyX⟩)⟩
  rintro rfl; exact ha.2 hy.1
lemma exch_left' (hub : HasUpperBound M) (hmax : HasMaximizer M) {A X Y : Finset Student}
    (hX : X ∈ frontier M A) (hY : Y ∈ frontier M A) {x : Student} (hx : x ∈ X \ Y) :
    ∃ y ∈ Y \ X, insert y (X.erase x) ∈ frontier M A :=
  exch_left hub hmax _ X Y rfl hX hY x hx
lemma exch_right' (hub : HasUpperBound M) (hmax : HasMaximizer M) {A X Y : Finset Student}
    (hX : X ∈ frontier M A) (hY : Y ∈ frontier M A) {x : Student} (hx : x ∈ X \ Y) :
    ∃ y ∈ Y \ X, insert x (Y.erase y) ∈ frontier M A :=
  exch_right hub hmax _ X Y rfl hX hY x hx
end Exchange
end DistPrefMarket
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
namespace DistPrefMarket
variable {Student : Type*} [Fintype Student] [DecidableEq Student]
def plt (π : LinearOrder Student) (a b : Student) : Prop := letI := π; a < b
lemma plt_irrefl (π : LinearOrder Student) (a : Student) : ¬ plt π a a := by
  letI := π; exact lt_irrefl a
lemma plt_trans (π : LinearOrder Student) {a b c : Student} (h1 : plt π a b) (h2 : plt π b c) :
    plt π a c := by
  letI := π; exact lt_trans (α := Student) h1 h2
lemma plt_asymm (π : LinearOrder Student) {a b : Student} (h1 : plt π a b) : ¬ plt π b a := by
  letI := π; exact lt_asymm (α := Student) h1
lemma plt_total (π : LinearOrder Student) {a b : Student} (h : a ≠ b) : plt π a b ∨ plt π b a := by
  letI := π; exact lt_or_gt_of_ne (α := Student) h
lemma priorityAbove_iff (π : LinearOrder Student) (a b : Student) :
    PriorityAbove π a b ↔ a = b ∨ plt π a b := Iff.rfl
noncomputable def before (π : LinearOrder Student) (G : Finset Student) (x : Student) :
    Finset Student := by
  classical exact G.filter (fun y => plt π y x)
@[simp] lemma mem_before {π : LinearOrder Student} {G : Finset Student} {x y : Student} :
    y ∈ before π G x ↔ y ∈ G ∧ plt π y x := by
  unfold before; simp
lemma before_subset (π : LinearOrder Student) (G : Finset Student) (x : Student) :
    before π G x ⊆ G := fun y hy => (mem_before.mp hy).1
lemma mem_priorityList {π : LinearOrder Student} {A : Finset Student} {x : Student} :
    x ∈ priorityList π A ↔ x ∈ A := by
  unfold priorityList; exact Finset.mem_sort _
lemma priorityList_pairwise (π : LinearOrder Student) (A : Finset Student) :
    (priorityList π A).Pairwise (plt π) := by
  letI := π
  have h1 := Finset.pairwise_sort A (fun a b : Student => a ≤ b)
  have h2 := Finset.sort_nodup A (fun a b : Student => a ≤ b)
  unfold priorityList
  exact (h1.and h2).imp (fun {_ _} h => lt_of_le_of_ne h.1 h.2)
variable (M : SchoolModel Student)
def Indep (A B : Finset Student) : Prop := ∃ F, F ∈ frontier M A ∧ B ⊆ F
lemma greedyStep_pos {A B : Finset Student} {s : Student} (h : Indep M A (insert s B)) :
    greedyStep M A B s = insert s B := by
  unfold greedyStep; exact if_pos h
lemma greedyStep_neg {A B : Finset Student} {s : Student} (h : ¬ Indep M A (insert s B)) :
    greedyStep M A B s = B := by
  unfold greedyStep; exact if_neg h
lemma fold_spec (π : LinearOrder Student) (A : Finset Student) :
    ∀ (l : List Student) (B0 : Finset Student), l.Pairwise (plt π) →
      (∀ b ∈ B0, ∀ x ∈ l, plt π b x) →
      (l.foldl (greedyStep M A) B0 ⊆ B0 ∪ l.toFinset) ∧ B0 ⊆ l.foldl (greedyStep M A) B0 ∧
      ∀ x ∈ l, (x ∈ l.foldl (greedyStep M A) B0 ↔
        Indep M A (insert x (before π (l.foldl (greedyStep M A) B0) x))) := by
  intro l
  induction l with
  | nil =>
    intro B0 _ _
    simp
  | cons x t ih =>
    intro B0 hP hB0
    rw [List.pairwise_cons] at hP
    set B1 := greedyStep M A B0 x with hB1
    have hB1sub : B1 ⊆ insert x B0 := by
      by_cases hQ : Indep M A (insert x B0)
      · rw [hB1, greedyStep_pos M hQ]
      · rw [hB1, greedyStep_neg M hQ]; exact Finset.subset_insert _ _
    have hB0B1 : B0 ⊆ B1 := by
      by_cases hQ : Indep M A (insert x B0)
      · rw [hB1, greedyStep_pos M hQ]; exact Finset.subset_insert _ _
      · rw [hB1, greedyStep_neg M hQ]
    have hB1t : ∀ b ∈ B1, ∀ y ∈ t, plt π b y := by
      intro b hb y hy
      rcases Finset.mem_insert.mp (hB1sub hb) with rfl | hb
      · exact hP.1 y hy
      · exact hB0 b hb y (List.mem_cons_of_mem _ hy)
    obtain ⟨ih1, ih2, ih3⟩ := ih B1 hP.2 hB1t
    simp only [List.foldl_cons]
    have hxt : x ∉ t := fun h => plt_irrefl π x (hP.1 x h)
    refine ⟨?_, hB0B1.trans ih2, ?_⟩
    · intro z hz
      have := ih1 hz
      rw [Finset.mem_union] at this ⊢
      rcases this with h | h
      · rcases Finset.mem_insert.mp (hB1sub h) with rfl | h
        · right; simp
        · left; exact h
      · right; simp only [List.toFinset_cons, Finset.mem_insert, List.mem_toFinset] at h ⊢
        exact Or.inr h
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · have hbef : before π (t.foldl (greedyStep M A) B1) y = B0 := by
          ext z
          rw [mem_before]
          constructor
          · rintro ⟨hz, hzy⟩
            rcases Finset.mem_union.mp (ih1 hz) with h | h
            · rcases Finset.mem_insert.mp (hB1sub h) with rfl | h
              · exact absurd hzy (plt_irrefl π _)
              · exact h
            · exact absurd hzy (plt_asymm π (hP.1 z (List.mem_toFinset.mp h)))
          · intro hz
            exact ⟨ih2 (hB0B1 hz), hB0 z hz y (List.mem_cons_self)⟩
        rw [hbef]
        have hyB0 : y ∉ B0 := fun h => plt_irrefl π y (hB0 y h y List.mem_cons_self)
        constructor
        · intro hyR
          rcases Finset.mem_union.mp (ih1 hyR) with h | h
          · by_contra hQ
            rw [hB1, greedyStep_neg M hQ] at h
            exact hyB0 h
          · exact absurd (List.mem_toFinset.mp h) hxt
        · intro hQ
          apply ih2
          rw [hB1, greedyStep_pos M hQ]
          exact Finset.mem_insert_self _ _
      · exact ih3 y hy
lemma fold_indep (A : Finset Student) :
    ∀ (l : List Student) (B0 : Finset Student), Indep M A B0 →
      Indep M A (l.foldl (greedyStep M A) B0) := by
  intro l
  induction l with
  | nil => intro B0 h; exact h
  | cons x t ih =>
    intro B0 h
    simp only [List.foldl_cons]
    apply ih
    by_cases hQ : Indep M A (insert x B0)
    · rw [greedyStep_pos M hQ]; exact hQ
    · rw [greedyStep_neg M hQ]; exact h
variable {M}
lemma dc_subset (π : LinearOrder Student) (A : Finset Student) :
    distributionalChoice M π A ⊆ A := by
  have := (fold_spec M π A (priorityList π A) ∅ (priorityList_pairwise π A) (by simp)).1
  intro x hx
  have := this hx
  simp only [Finset.empty_union, List.mem_toFinset] at this
  exact mem_priorityList.mp this
lemma mem_dc_iff (π : LinearOrder Student) (A : Finset Student) {x : Student} (hx : x ∈ A) :
    x ∈ distributionalChoice M π A ↔
      Indep M A (insert x (before π (distributionalChoice M π A) x)) :=
  (fold_spec M π A (priorityList π A) ∅ (priorityList_pairwise π A) (by simp)).2.2 x
    (mem_priorityList.mpr hx)
lemma dc_indep (π : LinearOrder Student) (A : Finset Student) :
    Indep M A (distributionalChoice M π A) := by
  obtain ⟨F, hF⟩ := frontier_nonempty (M := M) A
  exact fold_indep M A _ ∅ ⟨F, hF, Finset.empty_subset _⟩
lemma dc_mem_frontier (π : LinearOrder Student) (A : Finset Student) :
    distributionalChoice M π A ∈ frontier M A := by
  obtain ⟨F, hF, hGF⟩ := dc_indep (M := M) π A
  suffices hFG : F ⊆ distributionalChoice M π A by
    rw [Finset.Subset.antisymm hGF hFG]; exact hF
  intro x hxF
  rw [mem_dc_iff π A (frontier_subset hF hxF)]
  refine ⟨F, hF, Finset.insert_subset hxF ((before_subset _ _ _).trans hGF)⟩
lemma dc_card (π : LinearOrder Student) (A : Finset Student) :
    (distributionalChoice M π A).card = min M.q A.card :=
  frontier_card (dc_mem_frontier π A)
lemma dc_isChoiceRule (π : LinearOrder Student) : IsChoiceRule M (distributionalChoice M π) :=
  fun A => ⟨dc_subset π A, by rw [dc_card]; exact min_le_left _ _⟩
lemma dc_nonWasteful (π : LinearOrder Student) : NonWasteful M (distributionalChoice M π) :=
  fun A => dc_card π A
lemma distMax_of_frontier {Ch : ChoiceRule Student} (h : ∀ A, Ch A ∈ frontier M A) :
    DistributionallyMaximal M Ch := by
  intro A B hBA hcard hB
  exact frontier_not_dom (h A) ⟨hBA, by rw [hcard]; exact (h A).1.2⟩ hB
lemma frontier_of_nw_dm {Ch : ChoiceRule Student} (hnw : NonWasteful M Ch)
    (hdm : DistributionallyMaximal M Ch) (hCh : IsChoiceRule M Ch) (A : Finset Student) :
    Ch A ∈ frontier M A := by
  refine ⟨⟨(hCh A).1, hnw A⟩, ?_⟩
  rintro ⟨C, hC, hCA⟩
  exact hdm A C hC.1 (by rw [hC.2, hnw A]) hCA
lemma dc_distMax (π : LinearOrder Student) : DistributionallyMaximal M (distributionalChoice M π) :=
  distMax_of_frontier (dc_mem_frontier π)
lemma prefix_subset_dc (π : LinearOrder Student) {A K F : Finset Student} (hKA : K ⊆ A)
    (hpre : ∀ k ∈ K, ∀ a ∈ A, plt π a k → a ∈ K) (hF : F ∈ frontier M A) (hKF : K ⊆ F) :
    K ⊆ distributionalChoice M π A := by
  intro k hk
  rw [mem_dc_iff π A (hKA hk)]
  refine ⟨F, hF, Finset.insert_subset (hKF hk) ?_⟩
  intro z hz
  rw [mem_before] at hz
  exact hKF (hpre k hk z (dc_subset π A hz.1) hz.2)
lemma dc_plt_of_swap (π : LinearOrder Student) {A : Finset Student} {s s' : Student}
    (hs : s ∈ distributionalChoice M π A) (hs' : s' ∈ A \ distributionalChoice M π A)
    (hF : Indep M A (insert s' ((distributionalChoice M π A).erase s))) : plt π s s' := by
  set G := distributionalChoice M π A
  rw [Finset.mem_sdiff] at hs'
  have hne : s ≠ s' := by rintro rfl; exact hs'.2 hs
  rcases plt_total π hne with h | h
  · exact h
  exfalso
  apply hs'.2
  rw [mem_dc_iff π A hs'.1]
  obtain ⟨F, hF, hYF⟩ := hF
  refine ⟨F, hF, (Finset.insert_subset_insert _ ?_).trans hYF⟩
  intro z hz
  rw [mem_before] at hz
  rw [Finset.mem_erase]
  refine ⟨?_, hz.1⟩
  rintro rfl; exact plt_asymm π h hz.2
lemma dc_fje (π : LinearOrder Student) : FreeOfJustifiedEnvy M π (distributionalChoice M π) := by
  intro A s s' hs hs' hpref
  right
  apply dc_plt_of_swap π hs hs'
  have hG := dc_mem_frontier (M := M) π A
  rw [Finset.mem_sdiff] at hs'
  refine ⟨_, mem_frontier_of_pref hG (swap_nw hG.1 hs hs'.2 hs'.1) hpref, le_rfl⟩
lemma not_mem_minimal (π : LinearOrder Student) {A Y : Finset Student} (hY : Indep M A Y)
    {x : Student} (hxA : x ∈ A) (hxY : x ∈ Y)
    (hmin : ∀ z ∈ distributionalChoice M π A, plt π z x → z ∈ Y) :
    x ∈ distributionalChoice M π A := by
  rw [mem_dc_iff π A hxA]
  obtain ⟨F, hF, hYF⟩ := hY
  refine ⟨F, hF, Finset.insert_subset (hYF hxY) ?_⟩
  intro z hz
  rw [mem_before] at hz
  exact hYF (hmin z hz.1 hz.2)
lemma indep_of_frontier {A Y : Finset Student} (hY : Y ∈ frontier M A) : Indep M A Y :=
  ⟨Y, hY, le_rfl⟩
lemma exists_plt_min (π : LinearOrder Student) (D : Finset Student) (hD : D.Nonempty) :
    ∃ x ∈ D, ∀ z ∈ D, ¬ plt π z x := by
  letI := π
  refine ⟨D.min' hD, D.min'_mem hD, fun z hz h => ?_⟩
  exact not_lt.mpr (D.min'_le z hz) h
lemma eq_dc_of_frontier_fje (hub : HasUpperBound M) (hmax : HasMaximizer M)
    (π : LinearOrder Student) {A X : Finset Student} (hX : X ∈ frontier M A)
    (hfje : ∀ s ∈ X, ∀ s' ∈ A \ X, M.pref (insert s' (X.erase s)) X → PriorityAbove π s s') :
    X = distributionalChoice M π A := by
  set G := distributionalChoice M π A with hGdef
  have hG := dc_mem_frontier (M := M) π A
  by_contra hne
  have hD : (X \ G ∪ G \ X).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty, Finset.union_eq_empty, Finset.sdiff_eq_empty_iff_subset,
      Finset.sdiff_eq_empty_iff_subset] at h
    exact hne (Finset.Subset.antisymm h.1 h.2)
  obtain ⟨x, hxD, hxmin⟩ := exists_plt_min π _ hD
  rcases Finset.mem_union.mp hxD with hx | hx
  · rw [Finset.mem_sdiff] at hx
    apply hx.2
    refine not_mem_minimal π (indep_of_frontier hX) (frontier_subset hX hx.1) hx.1 ?_
    intro z hz hzx
    by_contra hzX
    exact hxmin z (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hz, hzX⟩)) hzx
  · obtain ⟨y, hy, hyF⟩ := exch_right' hub hmax hG hX hx
    rw [Finset.mem_sdiff] at hx hy
    have hpref : M.pref (insert x (X.erase y)) X := frontier_pref hub hyF hX
    rcases hfje y hy.1 x (Finset.mem_sdiff.mpr ⟨frontier_subset hG hx.1, hx.2⟩) hpref with h | h
    · exact hx.2 (h ▸ hy.1)
    · exact hxmin y (Finset.mem_union_left _ (Finset.mem_sdiff.mpr hy)) h
end DistPrefMarket
namespace DistPrefMarket.MatroidBridge
variable {α : Type*} [Fintype α] [DecidableEq α]
set_option linter.unusedSectionVars false
def BaseFamily (𝓑 : Set (Finset α)) : Prop :=
  (∃ X, X ∈ 𝓑) ∧ ∀ X, X ∈ 𝓑 → ∀ Y, Y ∈ 𝓑 → ∀ e ∈ X \ Y, ∃ f ∈ Y \ X, insert f (X.erase e) ∈ 𝓑
def SetBase (𝓑 : Set (Finset α)) (B : Set α) : Prop := ∃ X ∈ 𝓑, (X : Set α) = B
lemma setBase_exchange {𝓑 : Set (Finset α)} (h : BaseFamily 𝓑) :
    Matroid.ExchangeProperty (SetBase 𝓑) := by
  rintro _ _ ⟨X, hX, rfl⟩ ⟨Y, hY, rfl⟩ a ha
  have ha' : a ∈ X \ Y := by simpa using ha
  obtain ⟨f, hf, hfB⟩ := h.2 X hX Y hY a ha'
  refine ⟨f, by simpa using hf, insert f (X.erase a), hfB, ?_⟩
  ext x; simp [and_comm]
noncomputable def toMatroid {𝓑 : Set (Finset α)} (h : BaseFamily 𝓑) : Matroid α :=
  Matroid.ofIsBaseOfFinite (E := Set.univ) Set.finite_univ (SetBase 𝓑)
    (by obtain ⟨X, hX⟩ := h.1; exact ⟨_, X, hX, rfl⟩) (setBase_exchange h)
    (fun _ _ => Set.subset_univ _)
lemma toMatroid_E {𝓑 : Set (Finset α)} (h : BaseFamily 𝓑) : (toMatroid h).E = Set.univ := rfl
lemma toMatroid_isBase {𝓑 : Set (Finset α)} (h : BaseFamily 𝓑) (B : Set α) :
    (toMatroid h).IsBase B ↔ SetBase 𝓑 B := Iff.rfl
lemma isBase_coe_iff {𝓑 : Set (Finset α)} (h : BaseFamily 𝓑) (X : Finset α) :
    (toMatroid h).IsBase (X : Set α) ↔ X ∈ 𝓑 := by
  rw [toMatroid_isBase]
  constructor
  · rintro ⟨W, hW, hWX⟩
    rw [Finset.coe_inj] at hWX; rwa [← hWX]
  · intro hX; exact ⟨X, hX, rfl⟩
lemma indep_coe_iff {𝓑 : Set (Finset α)} (h : BaseFamily 𝓑) (I : Finset α) :
    (toMatroid h).Indep (I : Set α) ↔ ∃ B ∈ 𝓑, I ⊆ B := by
  rw [Matroid.indep_iff]
  constructor
  · rintro ⟨B, ⟨X, hX, rfl⟩, hIB⟩
    exact ⟨X, hX, by simpa using hIB⟩
  · rintro ⟨B, hB, hIB⟩
    exact ⟨B, ⟨B, hB, rfl⟩, by simpa using hIB⟩
theorem symm_exchange {𝓑 : Set (Finset α)} (h : BaseFamily 𝓑) {X Y : Finset α}
    (hX : X ∈ 𝓑) (hY : Y ∈ 𝓑) {e : α} (he : e ∈ X \ Y) :
    ∃ f ∈ Y \ X, insert f (X.erase e) ∈ 𝓑 ∧ insert e (Y.erase f) ∈ 𝓑 := by
  set M := toMatroid h with hM
  have hXb : M.IsBase (X : Set α) := (isBase_coe_iff h X).2 hX
  have hYb : M.IsBase (Y : Set α) := (isBase_coe_iff h Y).2 hY
  have heX : e ∈ X := (Finset.mem_sdiff.1 he).1
  have heY : e ∉ Y := (Finset.mem_sdiff.1 he).2
  have heX' : e ∈ (X : Set α) := by simpa using heX
  have heY' : e ∉ (Y : Set α) := by simpa using heY
  have hEuniv : ∀ x : α, x ∈ M.E := fun x => by rw [hM, toMatroid_E]; trivial
  have heclY : e ∈ M.closure (Y : Set α) := by rw [hYb.closure_eq]; exact hEuniv e
  have hC := hYb.indep.fundCircuit_isCircuit heclY heY'
  have hK := Matroid.fundCocircuit_isCocircuit heX' hXb
  have hne : (M.fundCircuit e (Y : Set α) ∩ M.fundCocircuit e (X : Set α)).Nonempty :=
    ⟨e, M.mem_fundCircuit e _, M.mem_fundCocircuit e _⟩
  obtain ⟨f, ⟨hfC, hfK⟩, hfe⟩ := (hC.isCocircuit_inter_nontrivial hK hne).exists_ne e
  have hfY : f ∈ (Y : Set α) := by
    have := M.fundCircuit_subset_insert e (Y : Set α) hfC
    rcases this with h1 | h1
    · exact absurd h1 hfe
    · exact h1
  have hfX : f ∉ (X : Set α) := by
    have := M.fundCocircuit_subset_insert_compl e (X : Set α) hfK
    rcases this with h1 | h1
    · exact absurd h1 hfe
    · exact h1.2
  have hind2 : M.Indep (insert e (Y : Set α) \ {f}) :=
    (hYb.indep.mem_fundCircuit_iff heclY heY').1 hfC
  have hb2 := hYb.exchange_isBase_of_indep' hfY heY' hind2
  have hfclX : f ∈ M.closure (X : Set α) := by rw [hXb.closure_eq]; exact hEuniv f
  have h1 : e ∈ M.fundCircuit f (X : Set α) :=
    (hXb.mem_fundCocircuit_iff_mem_fundCircuit (e := f) (f := e)).1 hfK
  have hind1 : M.Indep (insert f (X : Set α) \ {e}) :=
    (hXb.indep.mem_fundCircuit_iff hfclX hfX).1 h1
  have hb1 := hXb.exchange_isBase_of_indep' heX' hfX hind1
  refine ⟨f, Finset.mem_sdiff.2 ⟨by simpa using hfY, by simpa using hfX⟩, ?_, ?_⟩
  · rw [← isBase_coe_iff h]
    convert hb1 using 1
    ext x; simp only [Finset.coe_insert, Finset.coe_erase, Set.mem_insert_iff, Set.mem_sdiff,
      Set.mem_singleton_iff, Finset.mem_coe]
    constructor
    · rintro (rfl | ⟨h2, h3⟩)
      · exact ⟨Or.inl rfl, fun h4 => hfe h4⟩
      · exact ⟨Or.inr h2, h3⟩
    · rintro ⟨rfl | h3, h2⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨h3, h2⟩
  · rw [← isBase_coe_iff h]
    convert hb2 using 1
    ext x; simp only [Finset.coe_insert, Finset.coe_erase, Set.mem_insert_iff, Set.mem_sdiff,
      Set.mem_singleton_iff, Finset.mem_coe]
    constructor
    · rintro (rfl | ⟨h2, h3⟩)
      · exact ⟨Or.inl rfl, fun h4 => hfe h4.symm⟩
      · exact ⟨Or.inr h2, h3⟩
    · rintro ⟨rfl | h3, h2⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨h3, h2⟩
theorem closure_claim {𝓑 : Set (Finset α)} (h : BaseFamily 𝓑) {J : Finset α} {s : α}
    (hs : s ∉ J) (hJs : insert s J ∈ 𝓑) {I : Finset α} (hI : ∃ B ∈ 𝓑, I ⊆ B)
    (hIs : ¬ ∃ B ∈ 𝓑, insert s I ⊆ B) : ∃ y ∈ I, y ∉ J ∧ insert y J ∈ 𝓑 := by
  set M := toMatroid h with hM
  have hEuniv : ∀ x : α, x ∈ M.E := fun x => by rw [hM, toMatroid_E]; trivial
  by_contra hno
  push Not at hno
  have hJsb : M.IsBase ((insert s J : Finset α) : Set α) := (isBase_coe_iff h _).2 hJs
  have hJsb' : M.IsBase (insert s (J : Set α)) := by simpa using hJsb
  have hJi : M.Indep (J : Set α) := hJsb'.indep.subset (Set.subset_insert _ _)
  have hIi : M.Indep (I : Set α) := (indep_coe_iff h I).2 hI
  have hs' : s ∉ (J : Set α) := by simpa using hs
  have hIcl : (I : Set α) ⊆ M.closure (J : Set α) := by
    intro y hy
    have hyI : y ∈ I := by simpa using hy
    by_cases hyJ : y ∈ J
    · exact M.subset_closure _ (fun x hx => hEuniv x) (by simpa using hyJ)
    · by_contra hycl
      have hyJ' : y ∉ (J : Set α) := by simpa using hyJ
      have hind : M.Indep (insert y (J : Set α)) :=
        (hJi.notMem_closure_iff_of_notMem hyJ' (hEuniv y)).1 hycl
      have hb := Matroid.insert_isBase_of_insert_indep hs' hyJ' hJsb' hind
      have hb' : M.IsBase ((insert y J : Finset α) : Set α) := by simpa using hb
      exact hno y hyI hyJ ((isBase_coe_iff h _).1 hb')
  have hsI : s ∉ I := by
    intro hsI
    obtain ⟨B, hB, hIB⟩ := hI
    exact hIs ⟨B, hB, by rw [Finset.insert_eq_of_mem hsI]; exact hIB⟩
  have hsI' : s ∉ (I : Set α) := by simpa using hsI
  have hscl : s ∈ M.closure (I : Set α) := by
    by_contra hn
    have hind : M.Indep (insert s (I : Set α)) :=
      (hIi.notMem_closure_iff_of_notMem hsI' (hEuniv s)).1 hn
    have hind' : M.Indep ((insert s I : Finset α) : Set α) := by simpa using hind
    exact hIs ((indep_coe_iff h _).1 hind')
  have hsJ : s ∈ M.closure (J : Set α) :=
    M.closure_subset_closure_of_subset_closure hIcl hscl
  have hnot : s ∉ M.closure (J : Set α) :=
    (hJi.notMem_closure_iff_of_notMem hs' (hEuniv s)).2 hJsb'.indep
  exact hnot hsJ
end DistPrefMarket.MatroidBridge
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.unusedVariables false
namespace DistPrefMarket
variable {Student : Type*} [Fintype Student] [DecidableEq Student]
lemma blockKey_injective (blk : Student → ℕ) :
    Function.Injective (fun x : Student =>
      blk x * Fintype.card Student + (Fintype.equivFin Student x : ℕ)) := by
  intro a b h
  simp only at h
  have hN : ∀ x : Student, (Fintype.equivFin Student x : ℕ) < Fintype.card Student :=
    fun x => (Fintype.equivFin Student x).isLt
  have h1 : (blk a * Fintype.card Student + (Fintype.equivFin Student a : ℕ)) %
      Fintype.card Student = (Fintype.equivFin Student a : ℕ) := by
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (hN a)]
  have h2 : (blk b * Fintype.card Student + (Fintype.equivFin Student b : ℕ)) %
      Fintype.card Student = (Fintype.equivFin Student b : ℕ) := by
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (hN b)]
  rw [h] at h1
  rw [h1] at h2
  exact (Fintype.equivFin Student).injective (Fin.ext h2)
noncomputable def blockOrder (blk : Student → ℕ) : LinearOrder Student :=
  LinearOrder.lift' _ (blockKey_injective blk)
lemma blockOrder_plt_iff (blk : Student → ℕ) (a b : Student) :
    plt (blockOrder blk) a b ↔
      blk a * Fintype.card Student + (Fintype.equivFin Student a : ℕ) <
        blk b * Fintype.card Student + (Fintype.equivFin Student b : ℕ) := Iff.rfl
lemma blockOrder_plt (blk : Student → ℕ) {a b : Student} (h : blk a < blk b) :
    plt (blockOrder blk) a b := by
  rw [blockOrder_plt_iff]
  have hN : ∀ x : Student, (Fintype.equivFin Student x : ℕ) < Fintype.card Student :=
    fun x => (Fintype.equivFin Student x).isLt
  have := hN a
  have h2 : (blk a + 1) * Fintype.card Student ≤ blk b * Fintype.card Student :=
    Nat.mul_le_mul_right _ h
  rw [Nat.add_mul, one_mul] at h2
  omega
lemma blockOrder_le (blk : Student → ℕ) {a b : Student} (h : plt (blockOrder blk) a b) :
    blk a ≤ blk b := by
  by_contra h'
  push Not at h'
  exact plt_asymm _ h (blockOrder_plt blk h')
variable {M : SchoolModel Student}
theorem dc_isUnique (hub : HasUpperBound M) (hmax : HasMaximizer M) (π : LinearOrder Student) :
    IsUniqueAxiomaticChoice M π (distributionalChoice M π) := by
  refine ⟨dc_isChoiceRule π, dc_nonWasteful π, dc_distMax π, dc_fje π, ?_⟩
  intro Ch hCh hnw hdm hfje
  funext A
  exact eq_dc_of_frontier_fje hub hmax π (frontier_of_nw_dm hnw hdm hCh A)
    (fun s hs s' hs' hp => hfje A s s' hs hs' hp)
lemma swap_count_le (π : LinearOrder Student) {Y : Finset Student} {x y : Student} (hy : y ∈ Y)
    (hx : x ∉ Y) (hxy : plt π x y) (z : Student) :
    priorityUpperCount π Y z ≤ priorityUpperCount π (insert x (Y.erase y)) z := by
  unfold priorityUpperCount
  letI := π
  have hYe : Y = insert y (Y.erase y) := (Finset.insert_erase hy).symm
  have hxe : x ∉ Y.erase y := fun h => hx (Finset.mem_of_mem_erase h)
  have hye : y ∉ Y.erase y := Finset.notMem_erase y Y
  conv_lhs => rw [hYe]
  rw [Finset.filter_insert, Finset.filter_insert]
  have hxy' : x < y := hxy
  by_cases hyz : y ≤ z
  · have hxz : x ≤ z := le_trans hxy'.le hyz
    rw [if_pos hyz, if_pos hxz,
      Finset.card_insert_of_notMem (fun h => hye (Finset.mem_of_mem_filter _ h)),
      Finset.card_insert_of_notMem (fun h => hxe (Finset.mem_of_mem_filter _ h))]
  · rw [if_neg hyz]
    split_ifs
    · exact Finset.card_le_card (Finset.subset_insert _ _)
    · exact le_rfl
lemma priorityDominates_refl (π : LinearOrder Student) (A : Finset Student) :
    PriorityDominates π A A := ⟨le_rfl, fun _ => le_rfl⟩
lemma priorityDominates_trans (π : LinearOrder Student) {A B C : Finset Student}
    (h1 : PriorityDominates π A B) (h2 : PriorityDominates π B C) : PriorityDominates π A C :=
  ⟨h2.1.trans h1.1, fun x => (h2.2 x).trans (h1.2 x)⟩
lemma dc_dominates (hub : HasUpperBound M) (hmax : HasMaximizer M) (π : LinearOrder Student)
    {A : Finset Student} :
    ∀ (n : ℕ) (Y : Finset Student), (Y \ distributionalChoice M π A).card = n →
      Y ∈ frontier M A → PriorityDominates π (distributionalChoice M π A) Y := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro Y hn hY
  have hG := dc_mem_frontier (M := M) π A
  obtain ⟨G, hGdef⟩ : ∃ G, G = distributionalChoice M π A := ⟨_, rfl⟩
  rw [← hGdef] at hn hG ⊢
  by_cases hYG : Y = G
  · rw [hYG]; exact priorityDominates_refl π G
  have hD : (Y \ G ∪ G \ Y).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty, Finset.union_eq_empty, Finset.sdiff_eq_empty_iff_subset,
      Finset.sdiff_eq_empty_iff_subset] at h
    exact hYG (Finset.Subset.antisymm h.1 h.2)
  obtain ⟨x, hxD, hxmin⟩ := exists_plt_min π _ hD
  have hxG : x ∈ G \ Y := by
    rcases Finset.mem_union.mp hxD with hx | hx
    · exfalso
      rw [Finset.mem_sdiff] at hx
      apply hx.2
      rw [hGdef]
      refine not_mem_minimal π (indep_of_frontier hY) (frontier_subset hY hx.1) hx.1 ?_
      intro z hz hzx
      by_contra hzY
      rw [← hGdef] at hz
      exact hxmin z (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hz, hzY⟩)) hzx
    · exact hx
  obtain ⟨y, hy, hyF⟩ := exch_right' hub hmax hG hY hxG
  have hxy : plt π x y := by
    rcases plt_total π (show x ≠ y by
      rintro rfl; exact (Finset.mem_sdiff.mp hy).2 (Finset.mem_sdiff.mp hxG).1) with h | h
    · exact h
    · exact absurd h (hxmin y (Finset.mem_union_left _ hy))
  rw [Finset.mem_sdiff] at hy hxG
  have hsub : insert x (Y.erase y) \ G ⊆ (Y \ G).erase y := by
    intro z hz
    rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase] at hz
    rw [Finset.mem_erase, Finset.mem_sdiff]
    rcases hz.1 with rfl | h
    · exact absurd hxG.1 hz.2
    · exact ⟨h.1, h.2, hz.2⟩
  have hlt : (insert x (Y.erase y) \ G).card < n := by
    have := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_sdiff.mpr hy)] at this
    have : 0 < (Y \ G).card := Finset.card_pos.mpr ⟨y, Finset.mem_sdiff.mpr hy⟩
    have hn' : (Y \ G).card = n := hn
    omega
  have h1 := ih _ hlt (insert x (Y.erase y)) (by rw [hGdef]) hyF
  rw [← hGdef] at h1
  refine priorityDominates_trans π h1 ⟨?_, swap_count_le π hy.1 hxG.2 hxy⟩
  rw [swap_card hy.1 hxG.2]
theorem dc_theorem2 (hub : HasUpperBound M) (hmax : HasMaximizer M) (π : LinearOrder Student)
    (Ch : ChoiceRule Student) (hCh : IsChoiceRule M Ch) (A : Finset Student)
    (hne : Ch A ≠ distributionalChoice M π A) :
    (Ch A).card < (distributionalChoice M π A).card ∨
      StrictPref M (distributionalChoice M π A) (Ch A) ∨
      PriorityDominates π (distributionalChoice M π A) (Ch A) := by
  by_cases hlt : (Ch A).card < (distributionalChoice M π A).card
  · exact Or.inl hlt
  right
  push Not at hlt
  rw [dc_card] at hlt
  have hle : (Ch A).card ≤ min M.q A.card :=
    le_min (hCh A).2 (Finset.card_le_card (hCh A).1)
  have hnw : Ch A ∈ nonwastefulSets M A := ⟨(hCh A).1, le_antisymm hle hlt⟩
  by_cases hF : Ch A ∈ frontier M A
  · exact Or.inr (dc_dominates hub hmax π _ _ rfl hF)
  · exact Or.inl (strictPref_of_not_frontier hub (dc_mem_frontier π A) hnw hF)
section PI
variable (Ch : ChoiceRule Student) (hsub : ∀ X, Ch X ⊆ X)
include hsub in
lemma gen_irs (hirs : ∀ X s, s ∈ X → s ∉ Ch X → Ch (X.erase s) = Ch X) :
    ∀ (n : ℕ) (Y X : Finset Student), (Y \ X).card = n → X ⊆ Y → Ch Y ⊆ X → Ch X = Ch Y := by
  intro n
  induction n with
  | zero =>
    intro Y X hn hXY _
    rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset] at hn
    rw [Finset.Subset.antisymm hXY hn]
  | succ n ih =>
    intro Y X hn hXY hChY
    obtain ⟨z, hz⟩ : (Y \ X).Nonempty := Finset.card_pos.mp (by omega)
    rw [Finset.mem_sdiff] at hz
    have hzc : z ∉ Ch Y := fun h => hz.2 (hChY h)
    have he := hirs Y z hz.1 hzc
    have hcard : (Y.erase z \ X).card = n := by
      rw [Finset.erase_sdiff_comm, Finset.card_erase_of_mem (Finset.mem_sdiff.mpr hz)]; omega
    have := ih (Y.erase z) X hcard (fun x hx => Finset.mem_erase.mpr
      ⟨fun h => hz.2 (h ▸ hx), hXY hx⟩) (he ▸ hChY)
    rw [this, he]
include hsub in
lemma gen_sub (hs : ∀ X s t, s ∈ Ch X → t ∈ X → t ≠ s → s ∈ Ch (X.erase t)) :
    ∀ (n : ℕ) (Y X : Finset Student), (Y \ X).card = n → X ⊆ Y →
      ∀ s ∈ Ch Y, s ∈ X → s ∈ Ch X := by
  intro n
  induction n with
  | zero =>
    intro Y X hn hXY s hs' _
    rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset] at hn
    rwa [Finset.Subset.antisymm hXY hn]
  | succ n ih =>
    intro Y X hn hXY s hsY hsX
    obtain ⟨z, hz⟩ : (Y \ X).Nonempty := Finset.card_pos.mp (by omega)
    rw [Finset.mem_sdiff] at hz
    have hzs : z ≠ s := fun h => hz.2 (h ▸ hsX)
    have h1 := hs Y s z hsY hz.1 hzs
    have hcard : (Y.erase z \ X).card = n := by
      rw [Finset.erase_sdiff_comm, Finset.card_erase_of_mem (Finset.mem_sdiff.mpr hz)]; omega
    exact ih (Y.erase z) X hcard (fun x hx => Finset.mem_erase.mpr
      ⟨fun h => hz.2 (h ▸ hx), hXY hx⟩) s h1 hsX
include hsub in
lemma pi_of_irs_sub (hirs : ∀ X s, s ∈ X → s ∉ Ch X → Ch (X.erase s) = Ch X)
    (hs : ∀ X s t, s ∈ Ch X → t ∈ X → t ≠ s → s ∈ Ch (X.erase t)) : PathIndependent Ch := by
  intro A B
  have hXY : Ch A ∪ B ⊆ A ∪ B := Finset.union_subset_union (hsub A) le_rfl
  have hChY : Ch (A ∪ B) ⊆ Ch A ∪ B := by
    intro x hx
    by_cases hxA : x ∈ A
    · exact Finset.mem_union_left _
        (gen_sub Ch hsub hs _ (A ∪ B) A rfl Finset.subset_union_left x hx hxA)
    · have := hsub _ hx
      rw [Finset.mem_union] at this
      exact Finset.mem_union_right _ (this.resolve_left hxA)
  exact (gen_irs Ch hsub hirs _ _ _ rfl hXY hChY).symm
include hsub in
lemma irs_of_pi (hpi : PathIndependent Ch) {X Y : Finset Student} (h1 : Ch X ⊆ Y) (h2 : Y ⊆ X) :
    Ch Y = Ch X := by
  have := hpi X Y
  rw [Finset.union_eq_left.mpr h2, Finset.union_eq_right.mpr h1] at this
  exact this.symm
include hsub in
lemma sub_of_pi (hpi : PathIndependent Ch) {X Y : Finset Student} (hXY : X ⊆ Y) {s : Student}
    (hs : s ∈ Ch Y) (hsX : s ∈ X) : s ∈ Ch X := by
  have := hpi X (Y \ X)
  rw [Finset.union_sdiff_of_subset hXY] at this
  rw [this] at hs
  have := hsub _ hs
  rw [Finset.mem_union] at this
  rcases this with h | h
  · exact h
  · exact absurd hsX (Finset.mem_sdiff.mp h).2
end PI
lemma dc_irs (hub : HasUpperBound M) (hmax : HasMaximizer M) (π : LinearOrder Student)
    {A : Finset Student} {s : Student} (hsA : s ∈ A) (hs : s ∉ distributionalChoice M π A) :
    distributionalChoice M π (A.erase s) = distributionalChoice M π A := by
  set G := distributionalChoice M π A
  have hG := dc_mem_frontier (M := M) π A
  have hGsub : G ⊆ A.erase s := fun x hx =>
    Finset.mem_erase.mpr ⟨fun h => hs (h ▸ hx), dc_subset π A hx⟩
  have hG' : G ∈ frontier M (A.erase s) := frontier_of_subset hG hGsub (Finset.erase_subset _ _)
  refine (eq_dc_of_frontier_fje hub hmax π hG' ?_).symm
  intro t ht t' ht' hp
  rw [Finset.mem_sdiff] at ht'
  exact dc_fje π A t t' ht (Finset.mem_sdiff.mpr ⟨Finset.mem_of_mem_erase ht'.1, ht'.2⟩) hp
lemma frontier_baseFamily (hub : HasUpperBound M) (hmax : HasMaximizer M) (A : Finset Student) :
    MatroidBridge.BaseFamily (frontier M A) := by
  refine ⟨frontier_nonempty A, ?_⟩
  intro X hX Y hY e he
  exact exch_left' hub hmax hX hY he
lemma dc_sub (hub : HasUpperBound M) (hmax : HasMaximizer M) (hcoh : HasCoherence M)
    (π : LinearOrder Student) {A : Finset Student} {s ŝ : Student}
    (hs : s ∈ distributionalChoice M π A) (hŝA : ŝ ∈ A) (hne : ŝ ≠ s) :
    s ∈ distributionalChoice M π (A.erase ŝ) := by
  set A0 := distributionalChoice M π A with hA0
  set B0 := distributionalChoice M π (A.erase ŝ) with hB0
  have hA0F := dc_mem_frontier (M := M) π A
  have hB0F := dc_mem_frontier (M := M) π (A.erase ŝ)
  by_cases hŝ : ŝ ∉ A0
  · rw [hB0, dc_irs hub hmax π hŝA hŝ]; exact hs
  push Not at hŝ
  by_cases hsmall : (A.erase ŝ).card ≤ M.q
  · have := frontier_eq_of_card_le hB0F hsmall
    rw [hB0, this]
    exact Finset.mem_erase.mpr ⟨hne.symm, dc_subset π A hs⟩
  push Not at hsmall
  have hAq : M.q < A.card := lt_of_lt_of_le hsmall (Finset.card_le_card (Finset.erase_subset _ _))
  have hA0q := nw_card_eq_q hA0F.1 hAq
  have hB0q := nw_card_eq_q hB0F.1 hsmall
  by_contra hsB
  have hB0A : B0 ⊆ A := (dc_subset π _).trans (Finset.erase_subset _ _)
  have hŝB : ŝ ∉ B0 := fun h => (Finset.mem_erase.mp (dc_subset π _ h)).1 rfl
  have hB0nw : B0 ∈ nonwastefulSets M A := ⟨hB0A, by rw [hB0q, min_eq_left hAq.le]⟩
  by_cases hBF : B0 ∈ frontier M A
  · 
    obtain ⟨f, hf, h1, h2⟩ := MatroidBridge.symm_exchange (frontier_baseFamily hub hmax A)
      hA0F hBF (Finset.mem_sdiff.mpr ⟨hs, hsB⟩)
    rw [Finset.mem_sdiff] at hf
    have hlt1 : plt π s f := dc_plt_of_swap π hs
      (Finset.mem_sdiff.mpr ⟨hB0A hf.1, hf.2⟩) (indep_of_frontier h1)
    have h2' : insert s (B0.erase f) ∈ frontier M (A.erase ŝ) := by
      refine frontier_of_subset h2 ?_ (Finset.erase_subset _ _)
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact Finset.mem_erase.mpr ⟨hne.symm, dc_subset π A hs⟩
      · exact dc_subset π _ (Finset.mem_of_mem_erase hx)
    have hlt2 : plt π f s := dc_plt_of_swap π hf.1
      (Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hne.symm, dc_subset π A hs⟩, hsB⟩)
      (indep_of_frontier h2')
    exact plt_asymm π hlt1 hlt2
  · 
    have hstrict : StrictPref M A0 B0 := strictPref_of_not_frontier hub hA0F hB0nw hBF
    have hU : A0 ∪ B0 ⊆ A := Finset.union_subset (dc_subset π A) hB0A
    have hUq : M.q ≤ (A0 ∪ B0).card := hA0q ▸ Finset.card_le_card Finset.subset_union_left
    have hi : ∀ C, C ∈ nonwastefulSets M (A0 ∪ B0) → ŝ ∉ C → StrictPref M A0 C := by
      intro C hC hŝC
      have hCq : C.card = M.q := by rw [hC.2, min_eq_left hUq]
      have hC' : C ∈ nonwastefulSets M (A.erase ŝ) := by
        refine ⟨fun x hx => Finset.mem_erase.mpr ⟨fun h => hŝC (h ▸ hx), hU (hC.1 hx)⟩, ?_⟩
        rw [hCq, min_eq_left hsmall.le]
      exact strictPref_of_strict_pref M hstrict (frontier_pref_nw hub hB0F hC')
    have hii : ∀ C, C ∈ nonwastefulSets M (A0 ∪ B0) → ŝ ∈ C → M.pref A0 C := by
      intro C hC _
      have hCq : C.card = M.q := by rw [hC.2, min_eq_left hUq]
      exact frontier_pref_nw hub hA0F ⟨hC.1.trans hU, by rw [hCq, min_eq_left hAq.le]⟩
    have hiii : ∀ C, C ∈ nonwastefulSets M ((A0 ∪ B0).erase ŝ) → M.pref B0 C := by
      intro C hC
      have hq' : M.q ≤ ((A0 ∪ B0).erase ŝ).card := by
        rw [← hB0q]
        exact Finset.card_le_card (fun x hx => Finset.mem_erase.mpr
          ⟨fun h => hŝB (h ▸ hx), Finset.mem_union_right _ hx⟩)
      have hCq : C.card = M.q := by rw [hC.2, min_eq_left hq']
      refine frontier_pref_nw hub hB0F ⟨fun x hx => ?_, by rw [hCq, min_eq_left hsmall.le]⟩
      have := hC.1 hx
      rw [Finset.mem_erase] at this ⊢
      exact ⟨this.1, hU this.2⟩
    have hneAB : A0 ≠ B0 := fun h => hsB (h ▸ hs)
    obtain ⟨t, ht, t', ht', h1, h2⟩ := hcoh A0 B0 hneAB hA0q hB0q ŝ
      (Finset.mem_sdiff.mpr ⟨hŝ, hŝB⟩)
      ⟨s, Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_sdiff.mpr ⟨hs, hsB⟩⟩⟩ hi hii hiii
    rw [Finset.mem_erase, Finset.mem_sdiff] at ht
    rw [Finset.mem_sdiff] at ht'
    have hlt1 : plt π t t' := dc_plt_of_swap π ht.2.1
      (Finset.mem_sdiff.mpr ⟨hB0A ht'.1, ht'.2⟩)
      (indep_of_frontier (mem_frontier_of_pref hA0F
        (swap_nw hA0F.1 ht.2.1 ht'.2 (hB0A ht'.1)) h1.1))
    have htA' : t ∈ A.erase ŝ := Finset.mem_erase.mpr ⟨ht.1, dc_subset π A ht.2.1⟩
    have hlt2 : plt π t' t := dc_plt_of_swap π ht'.1 (Finset.mem_sdiff.mpr ⟨htA', ht.2.2⟩)
      (indep_of_frontier (mem_frontier_of_pref hB0F (swap_nw hB0F.1 ht'.1 ht.2.2 htA') h2.1))
    exact plt_asymm π hlt1 hlt2
theorem dc_pathIndependent (hub : HasUpperBound M) (hmax : HasMaximizer M)
    (hcoh : HasCoherence M) (π : LinearOrder Student) :
    PathIndependent (distributionalChoice M π) :=
  pi_of_irs_sub _ (dc_subset π) (fun X s hsX hs => dc_irs hub hmax π hsX hs)
    (fun X s t hs ht hts => dc_sub hub hmax hcoh π hs ht hts)
end DistPrefMarket
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.unusedVariables false
namespace DistPrefMarket
variable {Student : Type*} [Fintype Student] [DecidableEq Student]
variable {M : SchoolModel Student}
noncomputable def linOfRel (s : Student → Student → Prop) (h : IsLinearOrder Student s) :
    LinearOrder Student where
  le := s
  le_refl := fun a => by haveI := h; exact refl_of s a
  le_trans := fun a b c h1 h2 => by haveI := h; exact trans_of s h1 h2
  le_antisymm := fun a b h1 h2 => by haveI := h; exact antisymm_of s h1 h2
  le_total := fun a b => by haveI := h; exact total_of s a b
  toDecidableLE := Classical.decRel _
lemma plt_linOfRel {s : Student → Student → Prop} (h : IsLinearOrder Student s) {a b : Student}
    (hab : s a b) (hba : ¬ s b a) : plt (linOfRel s h) a b := by
  unfold plt
  letI := linOfRel s h
  exact lt_iff_le_not_ge.mpr ⟨hab, hba⟩
theorem dc_revealed_plt (π : LinearOrder Student) {a b : Student}
    (h : RevealsPriority M (distributionalChoice M π) a b) : plt π a b := by
  obtain ⟨A, ha, hb, hp⟩ := h
  have hG := dc_mem_frontier (M := M) π A
  rw [Finset.mem_sdiff] at hb
  exact dc_plt_of_swap π ha (Finset.mem_sdiff.mpr hb)
    (indep_of_frontier (mem_frontier_of_pref hG (swap_nw hG.1 ha hb.2 hb.1) hp))
theorem theorem4_main (hub : HasUpperBound M) (hmax : HasMaximizer M) (Ch : ChoiceRule Student)
    (hCh : IsChoiceRule M Ch) :
    (NonWasteful M Ch ∧ DistributionallyMaximal M Ch ∧ RevealedPriorityAcyclic M Ch) ↔
      ∃ π : LinearOrder Student, Ch = distributionalChoice M π := by
  constructor
  · rintro ⟨hnw, hdm, hacyc⟩
    let ρ := RevealsPriority M Ch
    let r : Student → Student → Prop := fun a b => a = b ∨ Relation.TransGen ρ a b
    have hpo : IsPartialOrder Student r :=
      { refl := fun a => Or.inl rfl
        trans := by
          rintro a b c (rfl | h1) (rfl | h2)
          · exact Or.inl rfl
          · exact Or.inr h2
          · exact Or.inr h1
          · exact Or.inr (h1.trans h2)
        antisymm := by
          rintro a b (rfl | h1) (h2 | h2)
          · rfl
          · rfl
          · exact h2.symm
          · exact absurd (h1.trans h2) (hacyc a) }
    obtain ⟨s, hs, hrs⟩ := extend_partialOrder r
    let π := linOfRel s hs
    have key : ∀ a b, Relation.TransGen ρ a b → plt π a b := by
      intro a b h
      refine plt_linOfRel hs (hrs a b (Or.inr h)) ?_
      intro hba
      haveI := hs
      have : a = b := antisymm_of s (hrs a b (Or.inr h)) hba
      subst this
      exact hacyc a h
    refine ⟨π, funext fun A => ?_⟩
    exact eq_dc_of_frontier_fje hub hmax π (frontier_of_nw_dm hnw hdm hCh A)
      (fun t ht t' ht' hp => Or.inr (key t t' (Relation.TransGen.single ⟨A, ht, ht', hp⟩)))
  · rintro ⟨π, rfl⟩
    refine ⟨dc_nonWasteful π, dc_distMax π, ?_⟩
    intro s h
    have : ∀ a b, Relation.TransGen (RevealsPriority M (distributionalChoice M π)) a b →
        plt π a b := by
      intro a b h
      induction h with
      | single h => exact dc_revealed_plt π h
      | tail _ h ih => exact plt_trans π ih (dc_revealed_plt π h)
    exact plt_irrefl π s (this s s h)
def NoViolation (M : SchoolModel Student) : Prop :=
  ∀ T A B i, ¬ BaseExchangeViolation M T A B i
lemma baseFamily_of_noViolation (hnv : NoViolation M) (T : Finset Student) :
    MatroidBridge.BaseFamily (frontier M T) := by
  refine ⟨frontier_nonempty T, ?_⟩
  intro X hX Y hY e he
  by_contra h
  push Not at h
  exact hnv T X Y e ⟨hX, hY, (by rintro rfl; simp at he), he, h⟩
theorem max_of_noViolation (hub : HasUpperBound M) (hnv : NoViolation M) : HasMaximizer M := by
  intro A B hne hA hB hopt
  have hTq : M.q ≤ (A ∪ B).card := hA ▸ Finset.card_le_card Finset.subset_union_left
  have hAF : A ∈ frontier M (A ∪ B) :=
    ⟨⟨Finset.subset_union_left, by rw [hA, min_eq_left hTq]⟩,
      fun ⟨C, hC, hCA⟩ => hCA.2 (hopt C hC).1⟩
  have hBF : B ∈ frontier M (A ∪ B) :=
    ⟨⟨Finset.subset_union_right, by rw [hB, min_eq_left hTq]⟩,
      fun ⟨C, hC, hCB⟩ => hCB.2 (hopt C hC).2⟩
  obtain ⟨a, ha⟩ : (A \ B).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty, Ne, Finset.sdiff_eq_empty_iff_subset]
    intro h; exact hne (Finset.eq_of_subset_of_card_le h (by rw [hA, hB]))
  obtain ⟨f, hf, h1, h2⟩ :=
    MatroidBridge.symm_exchange (baseFamily_of_noViolation hnv (A ∪ B)) hAF hBF ha
  exact ⟨a, ha, f, hf, frontier_indiff hub h1 hAF, frontier_indiff hub h2 hBF⟩
lemma dc_eq_of_violation {T S S' : Finset Student} {i : Student}
    (hv : BaseExchangeViolation M T S S' i) (π : LinearOrder Student)
    (hpre : ∀ x ∈ T, ∀ k ∈ S.erase i, plt π x k → x ∈ S.erase i)
    (hbelow : ∀ x ∈ T, plt π x i → x ∈ S.erase i ∨ x ∈ S' \ S) :
    distributionalChoice M π T = S := by
  obtain ⟨hS, hS', hne, hi, hviol⟩ := hv
  have hG := dc_mem_frontier (M := M) π T
  obtain ⟨G, hGdef⟩ : ∃ G, G = distributionalChoice M π T := ⟨_, rfl⟩
  rw [← hGdef] at hG ⊢
  have hT := card_gt_of_frontier_ne hS hS' hne
  have hSq := nw_card_eq_q hS.1 hT
  have hGq := nw_card_eq_q hG.1 hT
  have hiS := (Finset.mem_sdiff.mp hi).1
  have h1 : S.erase i ⊆ G := by
    rw [hGdef]
    exact prefix_subset_dc π ((Finset.erase_subset _ _).trans hS.1.1)
      (fun k hk a ha hak => hpre a ha k hk hak) hS
      (Finset.erase_subset _ _)
  have h2 : ∀ b ∈ S' \ S, b ∉ G := by
    intro b hb hbG
    have hsub : insert b (S.erase i) ⊆ G := Finset.insert_subset hbG h1
    have hcard : G.card ≤ (insert b (S.erase i)).card := by
      rw [swap_card hiS (Finset.mem_sdiff.mp hb).2, hSq, hGq]
    have := Finset.eq_of_subset_of_card_le hsub hcard
    exact hviol b hb (this ▸ hG)
  have h3 : i ∈ G := by
    rw [hGdef, mem_dc_iff π T (hS.1.1 hiS)]
    refine ⟨S, hS, Finset.insert_subset hiS ?_⟩
    intro z hz
    rw [mem_before, ← hGdef] at hz
    rcases hbelow z (hG.1.1 hz.1) hz.2 with h | h
    · exact Finset.mem_of_mem_erase h
    · exact absurd hz.1 (h2 z h)
  have hSG : S ⊆ G := by
    intro x hx
    by_cases hxi : x = i
    · rw [hxi]; exact h3
    · exact h1 (Finset.mem_erase.mpr ⟨hxi, hx⟩)
  exact (Finset.eq_of_subset_of_card_le hSG (by rw [hSq, hGq])).symm
theorem noViolation_of_pi (hub : HasUpperBound M)
    (hpi : ∀ π : LinearOrder Student, PathIndependent (distributionalChoice M π)) :
    NoViolation M := by
  classical
  intro T S S' s hv
  have hv' := hv
  obtain ⟨hS, hS', hne, hsd, hviol⟩ := hv
  rw [Finset.mem_sdiff] at hsd
  let blk : Student → ℕ := fun x =>
    if x ∈ S.erase s then 0 else if x ∈ S' \ S then 1 else if x = s then 2 else 3
  let π := blockOrder blk
  have hb0 : ∀ x, blk x = 0 → x ∈ S.erase s := by
    intro x hx; by_contra h; simp only [blk, if_neg h] at hx; split_ifs at hx
  have hbs : blk s = 2 := by
    have h1 : s ∉ S.erase s := Finset.notMem_erase s S
    have h2 : s ∉ S' \ S := fun h => (Finset.mem_sdiff.mp h).2 hsd.1
    simp only [blk, if_neg h1, if_neg h2, if_true]
  have hGT : distributionalChoice M π T = S := by
    refine dc_eq_of_violation hv' π ?_ ?_
    · intro x _ k hk hxk
      have h1 := blockOrder_le blk hxk
      have h2 : blk k = 0 := by simp only [blk, if_pos hk]
      exact hb0 x (by omega)
    · intro x _ hxs
      have h1 := blockOrder_le blk hxs
      rw [hbs] at h1
      by_contra h
      push Not at h
      have hxs' : x ≠ s := by rintro rfl; exact plt_irrefl π x hxs
      have : blk x = 3 := by simp only [blk, if_neg h.1, if_neg h.2, if_neg hxs']
      omega
  set U := S ∪ S' with hU
  have hUT : U ⊆ T := Finset.union_subset hS.1.1 hS'.1.1
  have hGU : distributionalChoice M π U = S := by
    rw [irs_of_pi _ (dc_subset π) (hpi π) (X := T) (Y := U) (by rw [hGT]; exact
      Finset.subset_union_left) hUT, hGT]
  set W := U.erase s with hW
  have hWU : W ⊆ U := Finset.erase_subset _ _
  have hS'W : S' ⊆ W := fun x hx =>
    Finset.mem_erase.mpr ⟨fun h => hsd.2 (h ▸ hx), Finset.mem_union_right _ hx⟩
  have hT := card_gt_of_frontier_ne hS hS' hne
  have hSq := nw_card_eq_q hS.1 hT
  have hS'q := nw_card_eq_q hS'.1 hT
  have hWq : M.q ≤ W.card := hS'q ▸ Finset.card_le_card hS'W
  have hGW := dc_mem_frontier (M := M) π W
  have hGWq : (distributionalChoice M π W).card = M.q := by rw [dc_card, min_eq_left hWq]
  have hsubW : S.erase s ⊆ distributionalChoice M π W := by
    intro x hx
    refine sub_of_pi _ (dc_subset π) (hpi π) hWU (by rw [hGU]; exact Finset.mem_of_mem_erase hx) ?_
    exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1,
      Finset.mem_union_left _ (Finset.mem_of_mem_erase hx)⟩
  obtain ⟨b, hbG, hbS⟩ : ∃ b ∈ distributionalChoice M π W, b ∉ S.erase s := by
    by_contra h
    push Not at h
    have := Finset.card_le_card (fun x hx => h x hx)
    rw [hGWq, Finset.card_erase_of_mem hsd.1, hSq] at this
    have := M.q_pos
    omega
  have hbW := dc_subset π W hbG
  rw [hW, Finset.mem_erase] at hbW
  have hbs : b ≠ s := hbW.1
  have hbS' : b ∈ S' \ S := by
    rcases Finset.mem_union.mp hbW.2 with h | h
    · exact absurd (Finset.mem_erase.mpr ⟨hbs, h⟩) hbS
    · exact Finset.mem_sdiff.mpr ⟨h, fun h' => hbS (Finset.mem_erase.mpr ⟨hbs, h'⟩)⟩
  have heq : insert b (S.erase s) = distributionalChoice M π W := by
    refine Finset.eq_of_subset_of_card_le (Finset.insert_subset hbG hsubW) ?_
    rw [hGWq, swap_card hsd.1 (Finset.mem_sdiff.mp hbS').2, hSq]
  apply hviol b hbS'
  rw [heq]
  refine mem_frontier_of_pref hS' ⟨(dc_subset π W).trans (hWU.trans hUT), ?_⟩
    (frontier_pref hub hGW (frontier_of_subset hS' hS'W (hWU.trans hUT)))
  rw [hGWq, min_eq_left hT.le]
theorem coh_of_pi (hub : HasUpperBound M) (hmax : HasMaximizer M)
    (hpi : ∀ π : LinearOrder Student, PathIndependent (distributionalChoice M π)) :
    HasCoherence M := by
  classical
  intro S S' hne hSq hS'q ŝ hŝ hnon hi hii hiii
  rw [Finset.mem_sdiff] at hŝ
  obtain ⟨s, hs⟩ := hnon
  rw [Finset.mem_erase, Finset.mem_sdiff] at hs
  set U := S ∪ S' with hUdef
  set W := U.erase ŝ with hWdef
  have hUq : M.q ≤ U.card := hSq ▸ Finset.card_le_card Finset.subset_union_left
  have hS'W : S' ⊆ W := fun x hx =>
    Finset.mem_erase.mpr ⟨fun h => hŝ.2 (h ▸ hx), Finset.mem_union_right _ hx⟩
  have hWq : M.q ≤ W.card := hS'q ▸ Finset.card_le_card hS'W
  have hSF : S ∈ frontier M U := by
    refine ⟨⟨Finset.subset_union_left, by rw [hSq, min_eq_left hUq]⟩, ?_⟩
    rintro ⟨C, hC, hCS⟩
    by_cases hŝC : ŝ ∈ C
    · exact hCS.2 (hii C hC hŝC)
    · exact hCS.2 (hi C hC hŝC).1
  have hS'F : S' ∈ frontier M W :=
    ⟨⟨hS'W, by rw [hS'q, min_eq_left hWq]⟩, fun ⟨C, hC, hCS⟩ => hCS.2 (hiii C hC)⟩
  let Z := S'.filter (fun y => insert s (S'.erase y) ∈ frontier M W)
  have hZS' : Z ⊆ S' := Finset.filter_subset _ _
  have hclaimA : ¬ Indep M W (insert s Z) := by
    rintro ⟨X, hX, hsub⟩
    obtain ⟨y, hy, hyF⟩ := exch_right' hub hmax hX hS'F
      (Finset.mem_sdiff.mpr ⟨hsub (Finset.mem_insert_self _ _), hs.2.2⟩)
    rw [Finset.mem_sdiff] at hy
    exact hy.2 (hsub (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hy.1, hyF⟩)))
  let blk : Student → ℕ := fun x => if x = ŝ then 0 else if x ∈ Z then 1 else if x = s then 2 else 3
  let π := blockOrder blk
  have hsZ : s ∉ Z := fun h => hs.2.2 (hZS' h)
  have hblk_s : blk s = 2 := by simp only [blk, if_neg hs.1, if_neg hsZ, if_true]
  have hblkZ : ∀ z ∈ Z, blk z = 1 := by
    intro z hz
    have : z ≠ ŝ := fun h => hŝ.2 (h ▸ hZS' hz)
    simp only [blk, if_neg this, if_pos hz]
  have hblk1 : ∀ x, blk x ≤ 1 → x = ŝ ∨ x ∈ Z := by
    intro x hx
    by_contra h
    push Not at h
    have hxs : blk x ≥ 2 := by
      simp only [blk, if_neg h.1, if_neg h.2]
      split_ifs <;> omega
    omega
  have hZG : Z ⊆ distributionalChoice M π W := by
    refine prefix_subset_dc π (hZS'.trans hS'W) ?_ hS'F hZS'
    intro k hk a ha hak
    have h1 := blockOrder_le blk hak
    rw [hblkZ k hk] at h1
    rcases hblk1 a h1 with rfl | h
    · exact absurd rfl (Finset.mem_erase.mp ha).1
    · exact h
  have hsWmem : s ∈ W := Finset.mem_erase.mpr ⟨hs.1, Finset.mem_union_left _ hs.2.1⟩
  have hsW : s ∉ distributionalChoice M π W := by
    intro h
    rw [mem_dc_iff π W hsWmem] at h
    apply hclaimA
    obtain ⟨F, hF, hsub⟩ := h
    refine ⟨F, hF, (Finset.insert_subset_insert _ ?_).trans hsub⟩
    intro z hz
    rw [mem_before]
    exact ⟨hZG hz, blockOrder_plt blk (by rw [hblkZ z hz, hblk_s]; norm_num)⟩
  have hUW : W ∪ {ŝ} = U := by
    rw [hWdef, Finset.union_comm, ← Finset.insert_eq, Finset.insert_erase]
    exact Finset.mem_union_left _ hŝ.1
  have hsU : s ∉ distributionalChoice M π U := by
    intro h
    have := hpi π W {ŝ}
    rw [hUW] at this
    rw [this] at h
    rcases Finset.mem_union.mp (dc_subset π _ h) with h' | h'
    · exact hsW h'
    · exact hs.1 (Finset.mem_singleton.mp h')
  have hsUmem : s ∈ U := Finset.mem_union_left _ hs.2.1
  have hI := (mem_dc_iff π U hsUmem).not.mp hsU
  obtain ⟨y, hyI, hyJ, hyF⟩ := MatroidBridge.closure_claim (frontier_baseFamily hub hmax U)
    (J := S.erase s) (s := s) (Finset.notMem_erase s S)
    (by rw [Finset.insert_erase hs.2.1]; exact hSF)
    ⟨distributionalChoice M π U, dc_mem_frontier π U, before_subset _ _ _⟩
    (fun ⟨B, hB, hsub⟩ => hI ⟨B, hB, hsub⟩)
  rw [mem_before] at hyI
  have hy2 := blockOrder_le blk hyI.2
  rw [hblk_s] at hy2
  have hy1 : blk y ≤ 1 := by
    by_contra h
    have hy' : blk y = 2 := by omega
    have : y = s := by
      simp only [blk] at hy'
      split_ifs at hy' with h1 h2 h3 <;> first | omega | exact h3
    exact plt_irrefl π s (this ▸ hyI.2)
  rcases hblk1 y hy1 with rfl | hyZ
  · exact absurd (Finset.mem_erase.mpr ⟨fun h => hs.1 h.symm, hŝ.1⟩) hyJ
  have hyZ' := Finset.mem_filter.mp hyZ
  have hyS : y ∉ S := fun h =>
    hyJ (Finset.mem_erase.mpr ⟨fun e => hs.2.2 (e ▸ hyZ'.1), h⟩)
  exact ⟨s, Finset.mem_erase.mpr ⟨hs.1, Finset.mem_sdiff.mpr ⟨hs.2.1, hs.2.2⟩⟩, y,
    Finset.mem_sdiff.mpr ⟨hyZ'.1, hyS⟩, frontier_indiff hub hyF hSF,
    frontier_indiff hub hyZ'.2 hS'F⟩
theorem theorem3_main (hub : HasUpperBound M) :
    (HasMaximizer M ∧ HasCoherence M) ↔
      ∀ π : LinearOrder Student, PathIndependent (distributionalChoice M π) := by
  constructor
  · rintro ⟨hmax, hcoh⟩ π
    exact dc_pathIndependent hub hmax hcoh π
  · intro hpi
    have hmax := max_of_noViolation hub (noViolation_of_pi hub hpi)
    exact ⟨hmax, coh_of_pi hub hmax hpi⟩
theorem claim1_main (hub : HasUpperBound M) {T S S' : Finset Student} {i : Student}
    (hmin : IsMinimalBaseExchangeViolation M T S S' i) :
    ∀ j ∈ (S \ S').erase i, ∀ k ∈ S' \ S, StrictPref M S' (insert j (S'.erase k)) := by
  intro j hj k hk
  obtain ⟨⟨hS, hS', hne, hi, hviol⟩, hmin⟩ := hmin
  rw [Finset.mem_erase, Finset.mem_sdiff] at hj
  rw [Finset.mem_sdiff] at hk hi
  have hnw : insert j (S'.erase k) ∈ nonwastefulSets M T :=
    swap_nw hS'.1 hk.1 hj.2.2 (hS.1.1 hj.2.1)
  by_contra hns
  have hF : insert j (S'.erase k) ∈ frontier M T := by
    by_contra hF; exact hns (strictPref_of_not_frontier hub hS' hnw hF)
  have hiS : i ∉ insert j (S'.erase k) := by
    rw [Finset.mem_insert, Finset.mem_erase]
    rintro (h | h)
    · exact hj.1 h.symm
    · exact hi.2 h.2
  have hv : BaseExchangeViolation M T S (insert j (S'.erase k)) i := by
    refine ⟨hS, hF, ?_, Finset.mem_sdiff.mpr ⟨hi.1, hiS⟩, ?_⟩
    · intro h; exact hiS (h ▸ hi.1)
    · intro b hb
      rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase] at hb
      rcases hb.1 with rfl | h
      · exact absurd hj.2.1 hb.2
      · exact hviol b (Finset.mem_sdiff.mpr ⟨h.2, hb.2⟩)
  have h1 := hmin _ _ _ _ hv
  have hsub : S \ insert j (S'.erase k) ⊆ (S \ S').erase j := by
    intro x hx
    rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase] at hx
    rw [Finset.mem_erase, Finset.mem_sdiff]
    refine ⟨fun h => hx.2 (Or.inl h), hx.1, fun h => hx.2 (Or.inr ⟨?_, h⟩)⟩
    rintro rfl; exact hk.2 hx.1
  have h2 := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem (Finset.mem_sdiff.mpr ⟨hj.2.1, hj.2.2⟩)] at h2
  have : 0 < (S \ S').card := Finset.card_pos.mpr ⟨j, Finset.mem_sdiff.mpr ⟨hj.2.1, hj.2.2⟩⟩
  omega
theorem noViolation_of_unique (hub : HasUpperBound M)
    (huniq : ∀ π : LinearOrder Student,
      IsUniqueAxiomaticChoice M π (distributionalChoice M π)) : NoViolation M := by
  classical
  intro T0 A0 B0 i0 hv0
  have hex : ∃ n, ∃ T A B i, BaseExchangeViolation M T A B i ∧ (A \ B).card = n :=
    ⟨_, T0, A0, B0, i0, hv0, rfl⟩
  obtain ⟨T, S, S', i, hv, hn⟩ := Nat.find_spec hex
  have hmin : IsMinimalBaseExchangeViolation M T S S' i :=
    ⟨hv, fun T' A' B' i' hv' => hn ▸ Nat.find_min' hex ⟨T', A', B', i', hv', rfl⟩⟩
  have hc1 := claim1_main hub hmin
  have hv' := hv
  obtain ⟨hS, hS', hne, hi, hviol⟩ := hv
  rw [Finset.mem_sdiff] at hi
  let blk : Student → ℕ := fun x =>
    if x ∈ S ∧ x ∈ S' then 0 else if x ∈ S ∧ x ≠ i then 1 else if x ∈ S' then 2
      else if x = i then 3 else 4
  let π := blockOrder blk
  have hbi : blk i = 3 := by
    have h1 : ¬ (i ∈ S ∧ i ∈ S') := fun h => hi.2 h.2
    have h2 : ¬ (i ∈ S ∧ i ≠ i) := fun h => h.2 rfl
    simp only [blk, if_neg h1, if_neg h2, if_neg hi.2, if_true]
  have hGT : distributionalChoice M π T = S := by
    refine dc_eq_of_violation hv' π ?_ ?_
    · intro x _ k hk hxk
      have h1 := blockOrder_le blk hxk
      rw [Finset.mem_erase] at hk
      have h2 : blk k ≤ 1 := by
        by_cases h3 : k ∈ S ∧ k ∈ S'
        · simp only [blk, if_pos h3]; omega
        · simp only [blk, if_neg h3, if_pos (show k ∈ S ∧ k ≠ i from ⟨hk.2, hk.1⟩)]; omega
      rw [Finset.mem_erase]
      by_contra h
      have h3 : ¬ (x ∈ S ∧ x ∈ S') := fun h3 => h ⟨fun e => hi.2 (e ▸ h3.2), h3.1⟩
      have h4 : ¬ (x ∈ S ∧ x ≠ i) := fun h4 => h ⟨h4.2, h4.1⟩
      have hx2 : blk x ≥ 2 := by
        simp only [blk, if_neg h3, if_neg h4]
        split_ifs <;> omega
      omega
    · intro x _ hxi
      have h1 := blockOrder_le blk hxi
      rw [hbi] at h1
      have hxi' : x ≠ i := by rintro rfl; exact plt_irrefl π x hxi
      by_cases h3 : x ∈ S ∧ x ∈ S'
      · exact Or.inl (Finset.mem_erase.mpr ⟨hxi', h3.1⟩)
      by_cases h4 : x ∈ S ∧ x ≠ i
      · exact Or.inl (Finset.mem_erase.mpr ⟨h4.2, h4.1⟩)
      by_cases h5 : x ∈ S'
      · exact Or.inr (Finset.mem_sdiff.mpr ⟨h5, fun h => h3 ⟨h, h5⟩⟩)
      exfalso
      have : blk x = 4 := by simp only [blk, if_neg h3, if_neg h4, if_neg h5, if_neg hxi']
      omega
  let Ch : ChoiceRule Student := Function.update (distributionalChoice M π) T S'
  have hChT : Ch T = S' := Function.update_self _ _ _
  have hChA : ∀ A, A ≠ T → Ch A = distributionalChoice M π A :=
    fun A hA => Function.update_of_ne hA _ _
  have hFr : ∀ A, Ch A ∈ frontier M A := by
    intro A
    by_cases hA : A = T
    · subst hA; rw [hChT]; exact hS'
    · rw [hChA A hA]; exact dc_mem_frontier π A
  have hCh : IsChoiceRule M Ch := fun A => ⟨(hFr A).1.1, nw_card_le_q (hFr A).1⟩
  have hnw : NonWasteful M Ch := fun A => (hFr A).1.2
  have hdm : DistributionallyMaximal M Ch := distMax_of_frontier hFr
  have hfje : FreeOfJustifiedEnvy M π Ch := by
    intro A k j hk hj hp
    by_cases hA : A = T
    · subst hA
      rw [hChT] at hk hj hp
      rw [Finset.mem_sdiff] at hj
      right
      have hbk : blk k ≤ 2 := by
        simp only [blk]
        split_ifs with h3 h4 h5 <;> first | omega | exact absurd hk h5
      by_cases hji : j = i
      · subst hji; exact blockOrder_plt blk (by omega)
      by_cases hjS : j ∈ S
      · have hbj : blk j = 1 := by
          have h3 : ¬ (j ∈ S ∧ j ∈ S') := fun h => hj.2 h.2
          simp only [blk, if_neg h3, if_pos (show j ∈ S ∧ j ≠ i from ⟨hjS, hji⟩)]
        by_cases hkS : k ∈ S
        · have hbk0 : blk k = 0 := by simp only [blk, if_pos (show k ∈ S ∧ k ∈ S' from ⟨hkS, hk⟩)]
          exact blockOrder_plt blk (by omega)
        · exact absurd hp (hc1 j (Finset.mem_erase.mpr ⟨hji, Finset.mem_sdiff.mpr ⟨hjS, hj.2⟩⟩)
            k (Finset.mem_sdiff.mpr ⟨hk, hkS⟩)).2
      · have hbj : blk j = 4 := by
          simp only [blk, if_neg (show ¬ (j ∈ S ∧ j ∈ S') from fun h => hjS h.1),
            if_neg (show ¬ (j ∈ S ∧ j ≠ i) from fun h => hjS h.1), if_neg hj.2, if_neg hji]
        exact blockOrder_plt blk (by omega)
    · rw [hChA A hA] at hk hj hp
      exact dc_fje π A k j hk hj hp
  have heq := (huniq π).2.2.2.2 Ch hCh hnw hdm hfje
  have := congrFun heq T
  rw [hChT, hGT] at this
  exact hne this.symm
theorem theorem1_main (hub : HasUpperBound M) :
    HasMaximizer M ↔
      ∀ π : LinearOrder Student, IsUniqueAxiomaticChoice M π (distributionalChoice M π) := by
  constructor
  · intro hmax π; exact dc_isUnique hub hmax π
  · intro huniq; exact max_of_noViolation hub (noViolation_of_unique hub huniq)
end DistPrefMarket
open DistPrefMarket in
theorem solution {Student : Type*} [Fintype Student] [DecidableEq Student]
    [Nonempty Student] (M : SchoolModel Student) (hub : HasUpperBound M)
    (hmax : HasMaximizer M) (Ch : ChoiceRule Student) (hCh : IsChoiceRule M Ch) :
    (NonWasteful M Ch ∧ DistributionallyMaximal M Ch ∧ RevealedPriorityAcyclic M Ch) ↔
      ∃ π : LinearOrder Student, Ch = distributionalChoice M π :=
  theorem4_main hub hmax Ch hCh
