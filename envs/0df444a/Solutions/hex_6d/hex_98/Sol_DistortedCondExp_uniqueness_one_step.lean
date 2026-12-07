-- Prove2me | solution 1 for DistortedCondExp.uniqueness_one_step
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-07T17:48:41.408302+00:00
-- url     : https://prove2.me/submissions/4a976709-31b8-4069-9f23-cb30f26bec4c

import Mathlib
import Definitions.hex_f3.hex_71.Def_DistortedCondExp_Distortion
import Definitions.hex_cc.hex_c3.Def_DistortedCondExp_Tree
import Definitions.hex_b3.hex_04.Def_DistortedCondExp_Dynamic

open MeasureTheory Set
open DistortedCondExp

private lemma lev_le {N : ℕ} (i : ℕ) (ω : Path N) : lev i ω ≤ i := by
  unfold lev
  calc (Finset.univ.filter fun m : Fin N => (m : ℕ) < i ∧ ω m = true).card
      ≤ (Finset.univ.filter fun m : Fin N => (m : ℕ) < i).card := by
        apply Finset.card_le_card
        intro m hm
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢
        exact hm.1
    _ = ((Finset.univ.filter fun m : Fin N => (m : ℕ) < i).image Fin.val).card :=
        (Finset.card_image_of_injective _ Fin.val_injective).symm
    _ ≤ (Finset.range i).card := by
        apply Finset.card_le_card
        intro m hm
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hm
        rcases hm with ⟨k, hk, rfl⟩
        exact Finset.mem_range.mpr hk
    _ = i := Finset.card_range i

private lemma lev_zero {N : ℕ} (ω : Path N) : lev 0 ω = 0 := by
  simp [lev]

private lemma lev_succ {N : ℕ} {i : ℕ} (hi : i < N) (ω : Path N) :
    lev (i + 1) ω = lev i ω + if ω ⟨i, hi⟩ = true then 1 else 0 := by
  unfold lev
  let S := Finset.univ.filter (fun m : Fin N => (m : ℕ) < i ∧ ω m = true)
  let S' := Finset.univ.filter (fun m : Fin N => (m : ℕ) < i + 1 ∧ ω m = true)
  have hnotmem : ⟨i, hi⟩ ∉ S := by simp [S]
  by_cases hω : ω ⟨i, hi⟩ = true
  · rw [if_pos hω]
    have heq : S' = insert ⟨i, hi⟩ S := by
      ext m
      simp only [S', S, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hm, hmt⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | heq
        · exact Or.inr ⟨hlt, hmt⟩
        · exact Or.inl (Fin.ext heq)
      · rintro (rfl | ⟨hlt, hmt⟩)
        · exact ⟨Nat.lt_succ_self i, hω⟩
        · exact ⟨Nat.lt_succ_of_lt hlt, hmt⟩
    rw [show S'.card = (insert ⟨i, hi⟩ S).card from congrArg Finset.card heq,
      Finset.card_insert_of_notMem hnotmem]
  · rw [if_neg hω, add_zero]
    have heq : S' = S := by
      ext m
      simp only [S', S, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hm, hmt⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | heq
        · exact ⟨hlt, hmt⟩
        · exfalso
          have hm' : m = ⟨i, hi⟩ := Fin.ext heq
          subst hm'
          exact hω hmt
      · rintro ⟨hlt, hmt⟩
        exact ⟨Nat.lt_succ_of_lt hlt, hmt⟩
    exact congrArg Finset.card heq

private lemma lev_congr_histAtom {N : ℕ} {i j : ℕ} (hji : j ≤ i) {ω ω' : Path N}
    (h : ω' ∈ histAtom i ω) : lev j ω' = lev j ω := by
  unfold lev
  congr 1
  ext m
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hm, hmt⟩
    exact ⟨hm, by rw [← h m (lt_of_lt_of_le hm hji)]; exact hmt⟩
  · rintro ⟨hm, hmt⟩
    exact ⟨hm, by rw [h m (lt_of_lt_of_le hm hji)]; exact hmt⟩

private def prefixWeight {N : ℕ} (r : ℕ → ℕ → ℝ) (i : ℕ) (ω : Path N) : ℝ :=
  ∏ m ∈ Finset.univ.filter (fun m : Fin N => (m : ℕ) < i),
    if ω m = true then r m (lev m ω) else 1 - r m (lev m ω)

private lemma prefixWeight_succ_update {N : ℕ} (r : ℕ → ℕ → ℝ) {i : ℕ} (hi : i < N)
    (ω : Path N) (b : Bool) :
    prefixWeight r (i + 1) (Function.update ω ⟨i, hi⟩ b) =
      (if b = true then r i (lev i ω) else 1 - r i (lev i ω)) * prefixWeight r i ω := by
  unfold prefixWeight
  let S := Finset.univ.filter (fun m : Fin N => (m : ℕ) < i)
  let S' := Finset.univ.filter (fun m : Fin N => (m : ℕ) < i + 1)
  have hS' : S' = insert ⟨i, hi⟩ S := by
    ext m
    simp only [S', S, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hm
      rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | heq
      · exact Or.inr hlt
      · exact Or.inl (Fin.ext heq)
    · rintro (rfl | hlt)
      · exact Nat.lt_succ_self i
      · exact Nat.lt_succ_of_lt hlt
  have hnotmem : ⟨i, hi⟩ ∉ S := by simp [S]
  have hmem_ha : Function.update ω ⟨i, hi⟩ b ∈ histAtom i ω := by
    intro m hm
    have hne : m ≠ ⟨i, hi⟩ := fun heq => by have := congrArg Fin.val heq; simp at this; omega
    exact Function.update_of_ne hne b ω
  change (∏ m ∈ S', _) = _
  rw [hS', Finset.prod_insert hnotmem]
  have hlev_i : lev i (Function.update ω ⟨i, hi⟩ b) = lev i ω :=
    lev_congr_histAtom le_rfl hmem_ha
  simp only [Function.update_self, hlev_i]
  congr 1
  apply Finset.prod_congr rfl
  intro m hm
  have hm_lt : (m : ℕ) < i := (Finset.mem_filter.mp hm).2
  have hne : m ≠ ⟨i, hi⟩ := fun heq => by have := congrArg Fin.val heq; simp at this; omega
  have hlev_m : lev m.1 (Function.update ω ⟨i, hi⟩ b) = lev m.1 ω :=
    lev_congr_histAtom (le_of_lt hm_lt) hmem_ha
  simp [Function.update_of_ne hne, hlev_m]

private lemma histAtom_split {N : ℕ} {i : ℕ} (hi : i < N) (ω : Path N) :
    histAtom i ω =
      histAtom (i + 1) (Function.update ω ⟨i, hi⟩ true) ∪
      histAtom (i + 1) (Function.update ω ⟨i, hi⟩ false) := by
  ext ω'
  simp only [mem_union, histAtom, mem_ofPred_eq]
  constructor
  · intro h
    cases hval : ω' ⟨i, hi⟩
    · right
      intro m hm
      rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | heq
      · rw [Function.update_of_ne (fun e => by have := congrArg Fin.val e; simp at this; omega)]
        exact h m hlt
      · have hm' : m = ⟨i, hi⟩ := Fin.ext heq
        subst hm'
        simpa using hval
    · left
      intro m hm
      rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | heq
      · rw [Function.update_of_ne (fun e => by have := congrArg Fin.val e; simp at this; omega)]
        exact h m hlt
      · have hm' : m = ⟨i, hi⟩ := Fin.ext heq
        subst hm'
        simpa using hval
  · rintro (h | h) m hm
    · have := h m (Nat.lt_succ_of_lt hm)
      rwa [Function.update_of_ne (fun e => by have := congrArg Fin.val e; simp at this; omega)] at this
    · have := h m (Nat.lt_succ_of_lt hm)
      rwa [Function.update_of_ne (fun e => by have := congrArg Fin.val e; simp at this; omega)] at this

private lemma histAtom_split_disjoint {N : ℕ} {i : ℕ} (hi : i < N) (ω : Path N) :
    Disjoint (histAtom (i + 1) (Function.update ω ⟨i, hi⟩ true))
      (histAtom (i + 1) (Function.update ω ⟨i, hi⟩ false)) := by
  rw [Set.disjoint_left]
  intro ω' h1 h2
  have ht := h1 ⟨i, hi⟩ (Nat.lt_succ_self i)
  have hf := h2 ⟨i, hi⟩ (Nat.lt_succ_self i)
  simp only [Function.update_self] at ht hf
  rw [ht] at hf
  exact Bool.noConfusion hf

private lemma prob_union_disjoint {N : ℕ} (r : ℕ → ℕ → ℝ) {A B : Set (Path N)}
    (hAB : Disjoint A B) : prob r (A ∪ B) = prob r A + prob r B := by
  classical
  unfold prob
  rw [← Finset.sum_union]
  · congr 1
    ext ω
    simp [Finset.mem_union, Finset.mem_filter]
  · rw [Finset.disjoint_left]
    intro ω h1 h2
    exact Set.disjoint_left.mp hAB (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2

private lemma prob_histAtom {N : ℕ} (r : ℕ → ℕ → ℝ) :
    ∀ d, d ≤ N → ∀ ω : Path N, prob r (histAtom (N - d) ω) = prefixWeight r (N - d) ω := by
  intro d
  induction d with
  | zero =>
    intro _ ω
    classical
    simp only [Nat.sub_zero]
    have hha : histAtom N ω = {ω} := by
      ext ω'
      simp only [histAtom, mem_ofPred_eq, mem_singleton_iff]
      constructor
      · intro h; funext m; exact h m m.2
      · rintro rfl m _; rfl
    have hfilt : Finset.univ.filter (fun m : Fin N => (m : ℕ) < N) = Finset.univ := by
      ext m; simp
    unfold prob prefixWeight
    rw [hha, hfilt]
    simp [Finset.sum_filter, pathWeight]
  | succ d ih =>
    intro hd ω
    have hi : N - (d + 1) < N := by omega
    have hsucc : N - (d + 1) + 1 = N - d := by omega
    rw [histAtom_split hi ω, prob_union_disjoint r (histAtom_split_disjoint hi ω)]
    rw [hsucc, ih (by omega), ih (by omega), ← hsucc]
    rw [prefixWeight_succ_update r hi ω true, prefixWeight_succ_update r hi ω false]
    simp only [↓reduceIte, Bool.false_eq_true]
    ring

private lemma prob_histAtom_eq {N : ℕ} (r : ℕ → ℕ → ℝ) {i : ℕ} (hi : i ≤ N) (ω : Path N) :
    prob r (histAtom i ω) = prefixWeight r i ω := by
  have h := prob_histAtom r (N - i) (by omega) ω
  have heq : N - (N - i) = i := by omega
  rwa [heq] at h

private lemma prob_univ {N : ℕ} (r : ℕ → ℕ → ℝ) : prob r (univ : Set (Path N)) = 1 := by
  have h := prob_histAtom_eq r (Nat.zero_le N) (fun _ => false)
  have hha : histAtom 0 (fun _ : Fin N => false) = univ := by
    ext ω; simp [histAtom]
  have hpw : prefixWeight r 0 (fun _ : Fin N => false) = 1 := by
    unfold prefixWeight
    have : Finset.univ.filter (fun m : Fin N => (m : ℕ) < 0) = ∅ := by ext m; simp
    rw [this, Finset.prod_empty]
  rwa [hha, hpw] at h

private lemma prefixWeight_pos {N : ℕ} {r : ℕ → ℕ → ℝ}
    (hr : ∀ i j, j ≤ i → i < N → 0 < r i j ∧ r i j < 1) (i : ℕ) (ω : Path N) :
    0 < prefixWeight r i ω := by
  unfold prefixWeight
  apply Finset.prod_pos
  intro m _
  have hrm := hr m.1 (lev m.1 ω) (lev_le m.1 ω) m.2
  split_ifs
  · exact hrm.1
  · linarith

private lemma prob_histAtom_step_true {N : ℕ} (r : ℕ → ℕ → ℝ) {i : ℕ} (hi : i < N) (ω : Path N) :
    prob r ({ω' : Path N | ω' ⟨i, hi⟩ = true} ∩ histAtom i ω) =
      r i (lev i ω) * prob r (histAtom i ω) := by
  have hset : {ω' : Path N | ω' ⟨i, hi⟩ = true} ∩ histAtom i ω =
      histAtom (i + 1) (Function.update ω ⟨i, hi⟩ true) := by
    ext ω'
    simp only [mem_inter_iff, mem_ofPred_eq, histAtom]
    constructor
    · rintro ⟨h1, h2⟩ m hm
      rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | heq
      · rw [Function.update_of_ne (fun e => by have := congrArg Fin.val e; simp at this; omega)]
        exact h2 m hlt
      · have hm' : m = ⟨i, hi⟩ := Fin.ext heq
        subst hm'
        simpa using h1
    · intro h
      refine ⟨by simpa using h ⟨i, hi⟩ (Nat.lt_succ_self i), fun m hm => ?_⟩
      have := h m (Nat.lt_succ_of_lt hm)
      rwa [Function.update_of_ne (fun e => by have := congrArg Fin.val e; simp at this; omega)] at this
  rw [hset, prob_histAtom_eq r (by omega), prob_histAtom_eq r (by omega),
    prefixWeight_succ_update r hi ω true]
  simp

private lemma cprob_step_true {N : ℕ} {r : ℕ → ℕ → ℝ}
    (hr : ∀ i j, j ≤ i → i < N → 0 < r i j ∧ r i j < 1) {i : ℕ} (hi : i < N) (ω : Path N) :
    cprob r {ω' : Path N | ω' ⟨i, hi⟩ = true} (histAtom i ω) = r i (lev i ω) := by
  unfold cprob
  rw [prob_histAtom_step_true r hi ω]
  have hp : prob r (histAtom i ω) ≠ 0 := by
    rw [prob_histAtom_eq r (by omega)]
    exact ne_of_gt (prefixWeight_pos hr i ω)
  exact mul_div_cancel_right₀ _ hp

private lemma G_eq_prob_lev {N : ℕ} {x p : ℕ → ℕ → ℝ} (htree : IsBinomialTree N x p)
    {i : ℕ} (hi : i ≤ N) (k : ℕ) :
    G N x p i k = prob p {ω : Path N | k ≤ lev i ω} := by
  unfold G
  split_ifs with hki
  · congr 1
    ext ω
    simp only [mem_ofPred_eq, X]
    exact (htree.1 i hi).le_iff_le hki (lev_le i ω)
  · symm
    have hempty : {ω : Path N | k ≤ lev i ω} = ∅ := by
      ext ω
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
      exact lt_of_le_of_lt (lev_le i ω) (not_le.mp hki)
    rw [hempty]
    classical
    simp [prob]

private lemma prob_mem_Icc {N : ℕ} {r : ℕ → ℕ → ℝ}
    (hr : ∀ i j, j ≤ i → i < N → 0 < r i j ∧ r i j < 1) (A : Set (Path N)) :
    prob r A ∈ Icc (0 : ℝ) 1 := by
  classical
  have hnonneg : ∀ ω : Path N, 0 ≤ pathWeight r ω := by
    intro ω
    unfold pathWeight
    apply Finset.prod_nonneg
    intro m _
    have hrm := hr m.1 (lev m.1 ω) (lev_le m.1 ω) m.2
    split_ifs <;> linarith
  constructor
  · unfold prob
    exact Finset.sum_nonneg (fun ω _ => hnonneg ω)
  · rw [← prob_univ r]
    unfold prob
    simp only [Finset.sum_filter]
    apply Finset.sum_le_sum
    intro ω _
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (mem_univ ω) h2
    · exact hnonneg ω
    · exact le_rfl

private noncomputable def ramp (a b : ℝ) (y : ℝ) : ℝ :=
  if y ≤ a then 0 else if y ≤ b then (y - a) / (b - a) else 1

private lemma ramp_InI {a b : ℝ} (hab : a < b) : InI (ramp a b) := by
  have hdenom : 0 < b - a := sub_pos.mpr hab
  let lin : ℝ → ℝ := fun y => (y - a) / (b - a)
  have hlin_cont : Continuous lin := by unfold lin; fun_prop
  have hlin_mono : Monotone lin := fun y₁ y₂ hy =>
    div_le_div_of_nonneg_right (sub_le_sub_right hy a) (le_of_lt hdenom)
  have hlin_a : lin a = 0 := by simp [lin]
  have hlin_b : lin b = 1 := by simp [lin, div_self (ne_of_gt hdenom)]
  have hcont_r : Continuous (fun y => if y ≤ b then lin y else 1) :=
    Continuous.if_le hlin_cont continuous_const continuous_id continuous_const
      (fun y hy => by rw [hy, hlin_b])
  have hcont : Continuous (ramp a b) :=
    Continuous.if_le continuous_const hcont_r continuous_id continuous_const
      (fun y hy => by simp [hy, if_pos (le_of_lt hab)])
  have hmono : Monotone (ramp a b) := by
    intro y₁ y₂ hy
    unfold ramp
    by_cases h1 : y₁ ≤ a
    · rw [if_pos h1]
      split_ifs with h2 h2'
      · exact le_rfl
      · exact div_nonneg (by linarith) (le_of_lt hdenom)
      · exact zero_le_one
    · rw [if_neg h1, if_neg (fun h => h1 (le_trans hy h))]
      by_cases h1' : y₁ ≤ b
      · rw [if_pos h1']
        by_cases h2' : y₂ ≤ b
        · rw [if_pos h2']
          exact hlin_mono hy
        · rw [if_neg h2']
          rw [← hlin_b]; exact hlin_mono h1'
      · rw [if_neg h1', if_neg (fun h => h1' (le_trans hy h))]
  have hnonneg : ∀ y, 0 ≤ ramp a b y := by
    intro y
    unfold ramp
    split_ifs with h1 h2
    · exact le_rfl
    · exact div_nonneg (by linarith) (le_of_lt hdenom)
    · exact zero_le_one
  have hbdd : BddAbove (range (ramp a b)) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨y, rfl⟩
    unfold ramp
    split_ifs with h1 h2
    · exact zero_le_one
    · rw [← hlin_b]; exact hlin_mono h2
    · exact le_rfl
  exact ⟨hcont, hmono, hnonneg, hbdd⟩

private lemma ramp_eq_zero {a b y : ℝ} (hy : y ≤ a) : ramp a b y = 0 := by
  simp [ramp, hy]

private lemma ramp_eq_one {a b y : ℝ} (hab : a < b) (hy : b ≤ y) : ramp a b y = 1 := by
  unfold ramp
  rw [if_neg (by linarith)]
  split_ifs with h
  · have heq : y = b := le_antisymm h hy
    rw [heq, div_self (ne_of_gt (sub_pos.mpr hab))]
  · rfl

private lemma integral_two_step {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (c₁ c₂ : ℝ) :
    ∫ y in Ioi (0 : ℝ), (if y ≤ a then c₁ else if y ≤ b then c₂ else 0) =
      a * c₁ + (b - a) * c₂ := by
  let f : ℝ → ℝ := fun y => if y ≤ a then c₁ else if y ≤ b then c₂ else 0
  have hunion1 : Ioi (0 : ℝ) = Ioc 0 b ∪ Ioi b := by
    ext y; simp only [mem_union, mem_Ioi, mem_Ioc]; constructor
    · intro hy; by_cases h : y ≤ b
      · exact Or.inl ⟨hy, h⟩
      · exact Or.inr (lt_of_not_ge h)
    · rintro (⟨hy, _⟩ | hy)
      · exact hy
      · linarith
  have hdisj1 : Disjoint (Ioc (0 : ℝ) b) (Ioi b) := by
    rw [Set.disjoint_left]; intro y h1 h2; linarith [h1.2, mem_Ioi.mp h2]
  have hunion2 : Ioc (0 : ℝ) b = Ioc 0 a ∪ Ioc a b := (Ioc_union_Ioc_eq_Ioc ha hab).symm
  have hdisj2 : Disjoint (Ioc (0 : ℝ) a) (Ioc a b) := by
    rw [Set.disjoint_left]; intro y h1 h2; linarith [h1.2, h2.1]
  have hf_Ioi : EqOn f (fun _ => (0 : ℝ)) (Ioi b) := by
    intro y hy
    have hgt : b < y := mem_Ioi.mp hy
    simp [f, not_le.mpr (lt_of_le_of_lt hab hgt), not_le.mpr hgt]
  have hf_Ioc1 : EqOn f (fun _ => c₁) (Ioc 0 a) := by
    intro y hy; simp [f, hy.2]
  have hf_Ioc2 : EqOn f (fun _ => c₂) (Ioc a b) := by
    intro y hy; simp [f, not_le.mpr hy.1, hy.2]
  have hint1 : IntegrableOn f (Ioc 0 a) volume :=
    (integrableOn_const (hs := measure_Ioc_lt_top.ne)).congr_fun hf_Ioc1.symm measurableSet_Ioc
  have hint2 : IntegrableOn f (Ioc a b) volume :=
    (integrableOn_const (hs := measure_Ioc_lt_top.ne)).congr_fun hf_Ioc2.symm measurableSet_Ioc
  have hint_Ioc : IntegrableOn f (Ioc 0 b) volume := by
    rw [hunion2]; exact hint1.union hint2
  have hint_Ioi : IntegrableOn f (Ioi b) volume :=
    (integrableOn_zero (μ := volume) (s := Ioi b)).congr_fun hf_Ioi.symm measurableSet_Ioi
  change ∫ y in Ioi (0 : ℝ), f y = a * c₁ + (b - a) * c₂
  rw [hunion1, setIntegral_union hdisj1 measurableSet_Ioi hint_Ioc hint_Ioi]
  rw [setIntegral_congr_fun measurableSet_Ioi hf_Ioi, integral_zero, add_zero]
  rw [hunion2, setIntegral_union hdisj2 measurableSet_Ioc hint1 hint2]
  rw [setIntegral_congr_fun measurableSet_Ioc hf_Ioc1,
    setIntegral_congr_fun measurableSet_Ioc hf_Ioc2]
  simp only [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le ha,
    Real.volume_real_Ioc_of_le hab, sub_zero]

private lemma integral_one_step (c : ℝ) :
    ∫ y in Ioi (0 : ℝ), (if y ≤ 1 then c else 0) = c := by
  have h := integral_two_step (le_refl (0 : ℝ)) zero_le_one 0 c
  have hcongr : EqOn (fun y : ℝ => if y ≤ 1 then c else 0)
      (fun y : ℝ => if y ≤ 0 then (0 : ℝ) else if y ≤ 1 then c else 0) (Ioi 0) := by
    intro y hy
    dsimp only
    rw [if_neg (not_le.mpr (mem_Ioi.mp hy))]
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, h]
  ring

theorem solution (N : ℕ) (x p : ℕ → ℕ → ℝ) (φ : ℕ → ℝ → ℝ)
    (htree : IsBinomialTree N x p) (hφ : ∀ n, 1 ≤ n → n ≤ N → IsDistortion (φ n))
    (h314 : Cond314 N x p φ)
    (Ψ : ℕ → ℕ → ℝ → ℝ → ℝ) (hΨ : IsDynamicDistortion N Ψ) (hTC : IsTimeConsistent N x p Ψ)
    (hinit : InitialCondition N x φ Ψ) :
    ∀ i k, k ≤ i → i < N → Ψ i (i + 1) (x i k) (p i k) = qPlus N x p φ i k := by
  have _ := hφ
  intro i k hki hiN
  by_cases hi0 : i = 0
  · subst hi0
    have hk0 : k = 0 := Nat.le_zero.mp hki
    subst hk0
    have hp00 : p 0 0 ∈ Icc (0 : ℝ) 1 := by
      have h := htree.2 0 0 le_rfl hiN
      exact ⟨le_of_lt h.1, le_of_lt h.2⟩
    rw [hinit 1 le_rfl hiN (p 0 0) hp00]
    unfold qPlus
    have hG00 : G N x p 0 0 = 1 := by
      rw [G_eq_prob_lev htree (Nat.zero_le N) 0]
      convert prob_univ p using 2
      ext ω; simp
    have hG01 : G N x p 0 1 = 0 := by simp [G]
    have hG11 : G N x p 1 1 = p 0 0 := by
      rw [G_eq_prob_lev htree hiN 1]
      have hset : {ω : Path N | 1 ≤ lev 1 ω} =
          {ω : Path N | ω ⟨0, hiN⟩ = true} ∩ histAtom 0 (fun _ => false) := by
        ext ω
        simp only [mem_inter_iff, mem_ofPred_eq, histAtom, not_lt_zero, IsEmpty.forall_iff]
        rw [lev_succ hiN ω, lev_zero]
        cases ω ⟨0, hiN⟩ <;> simp
      rw [hset, prob_histAtom_step_true p hiN (fun _ => false)]
      have hha : histAtom 0 (fun _ : Fin N => false) = univ := by ext ω; simp [histAtom]
      rw [hha, prob_univ, lev_zero, mul_one]
    simp [phiExt, hG00, hG01, hG11]
  · have hi_pos : 0 < i := Nat.pos_of_ne_zero hi0
    have hxk : x (i + 1) k < x (i + 1) (k + 1) :=
      htree.1 (i + 1) hiN (show k ≤ i + 1 by omega) (show k + 1 ≤ i + 1 by omega) (Nat.lt_succ_self k)
    let g : ℝ → ℝ := ramp (x (i + 1) k) (x (i + 1) (k + 1))
    have hg : InI g := ramp_InI hxk
    have hg_val : ∀ ω : Path N, g (X x (i + 1) ω) = if k + 1 ≤ lev (i + 1) ω then 1 else 0 := by
      intro ω
      unfold X g
      split_ifs with hle
      · apply ramp_eq_one hxk
        exact (htree.1 (i + 1) hiN).monotoneOn (show k + 1 ≤ i + 1 by omega) (lev_le (i + 1) ω) hle
      · apply ramp_eq_zero
        exact (htree.1 (i + 1) hiN).monotoneOn (lev_le (i + 1) ω) (show k ≤ i + 1 by omega) (by omega)
    let ω₀ : Path N := fun _ => false
    have htc_eq := hTC 0 i (i + 1) hi_pos (Nat.lt_succ_self i) hiN g hg ω₀
    -- Evaluate LHS = φ (i + 1) (G N x p (i + 1) (k + 1))
    have hha0 : histAtom 0 ω₀ = univ := by ext ω; simp [histAtom]
    have hcprob0 : ∀ A : Set (Path N), cprob p A (histAtom 0 ω₀) = prob p A := by
      intro A; simp [cprob, hha0, prob_univ]
    have hX0 : X x 0 ω₀ = x 0 0 := by simp [X, lev_zero]
    have hLHS : condE x p Ψ 0 (i + 1) (fun ω' => g (X x (i + 1) ω')) ω₀ =
        φ (i + 1) (G N x p (i + 1) (k + 1)) := by
      unfold condE
      rw [hX0]
      have hcongr : EqOn
          (fun y : ℝ => Ψ 0 (i + 1) (x 0 0) (cprob p {ω' | y ≤ g (X x (i + 1) ω')} (histAtom 0 ω₀)))
          (fun y : ℝ => if y ≤ 1 then φ (i + 1) (G N x p (i + 1) (k + 1)) else 0) (Ioi 0) := by
        intro y hy
        dsimp only
        have hy_pos : 0 < y := mem_Ioi.mp hy
        rw [hcprob0]
        by_cases hy1 : y ≤ 1
        · rw [if_pos hy1]
          have hset : {ω' : Path N | y ≤ g (X x (i + 1) ω')} =
              {ω' : Path N | k + 1 ≤ lev (i + 1) ω'} := by
            ext ω'
            simp only [mem_ofPred_eq, hg_val]
            split_ifs <;> constructor <;> intro h <;> linarith
          rw [hset, ← G_eq_prob_lev htree hiN (k + 1)]
          rw [hinit (i + 1) (by omega) hiN _ (by
            rw [G_eq_prob_lev htree hiN (k + 1)]; exact prob_mem_Icc htree.2 _)]
        · rw [if_neg hy1]
          have hset : {ω' : Path N | y ≤ g (X x (i + 1) ω')} = ∅ := by
            ext ω'
            simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, hg_val]
            split_ifs <;> linarith
          rw [hset]
          have hp0 : prob p (∅ : Set (Path N)) = 0 := by classical simp [prob]
          rw [hp0, (hΨ 0 (i + 1) (by omega) hiN).2 (x 0 0) |>.2.2.1]
      rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_one_step]
    -- Evaluate inner condE at every path ω
    let a : ℝ := Ψ i (i + 1) (x i k) (p i k)
    have ha_bounds : 0 < a ∧ a < 1 := by
      have hdist := (hΨ i (i + 1) (Nat.lt_succ_self i) hiN).2 (x i k)
      have hpik := htree.2 i k hki hiN
      have hp_mem : p i k ∈ Icc (0 : ℝ) 1 := ⟨le_of_lt hpik.1, le_of_lt hpik.2⟩
      constructor
      · rw [← hdist.2.2.1]
        exact hdist.2.1 (left_mem_Icc.mpr zero_le_one) hp_mem hpik.1
      · rw [← hdist.2.2.2]
        exact hdist.2.1 hp_mem (right_mem_Icc.mpr zero_le_one) hpik.2
    have hinner : ∀ ω : Path N,
        condE x p Ψ i (i + 1) (fun ω' => g (X x (i + 1) ω')) ω =
          if k + 1 ≤ lev i ω then 1 else if lev i ω = k then a else 0 := by
      intro ω
      have hdist := (hΨ i (i + 1) (Nat.lt_succ_self i) hiN).2 (X x i ω)
      have hhp : prob p (histAtom i ω) ≠ 0 := by
        rw [prob_histAtom_eq p (by omega)]
        exact ne_of_gt (prefixWeight_pos htree.2 i ω)
      unfold condE
      by_cases hgt : k + 1 ≤ lev i ω
      · rw [if_pos hgt]
        have hcongr : EqOn
            (fun y : ℝ => Ψ i (i + 1) (X x i ω)
              (cprob p {ω' | y ≤ g (X x (i + 1) ω')} (histAtom i ω)))
            (fun y : ℝ => if y ≤ 1 then (1 : ℝ) else 0) (Ioi 0) := by
          intro y hy
          dsimp only
          have hy_pos : 0 < y := mem_Ioi.mp hy
          by_cases hy1 : y ≤ 1
          · rw [if_pos hy1]
            have hsub : {ω' : Path N | y ≤ g (X x (i + 1) ω')} ∩ histAtom i ω = histAtom i ω := by
              ext ω'
              simp only [mem_inter_iff, mem_ofPred_eq, and_iff_right_iff_imp]
              intro hha
              rw [hg_val, if_pos]
              · exact hy1
              · rw [lev_succ hiN ω', lev_congr_histAtom le_rfl hha]; omega
            simp only [cprob, hsub, div_self hhp, hdist.2.2.2]
          · rw [if_neg hy1]
            have hempty : {ω' : Path N | y ≤ g (X x (i + 1) ω')} ∩ histAtom i ω = ∅ := by
              ext ω'
              simp only [mem_inter_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and,
                hg_val]
              intro h _; split_ifs at h <;> linarith
            have hp0 : prob p (∅ : Set (Path N)) = 0 := by classical simp [prob]
            simp only [cprob, hempty, hp0, zero_div, hdist.2.2.1]
        rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_one_step]
      · rw [if_neg hgt]
        by_cases heq : lev i ω = k
        · rw [if_pos heq]
          have hXeq : X x i ω = x i k := by simp [X, heq]
          have hcongr : EqOn
              (fun y : ℝ => Ψ i (i + 1) (X x i ω)
                (cprob p {ω' | y ≤ g (X x (i + 1) ω')} (histAtom i ω)))
              (fun y : ℝ => if y ≤ 1 then a else 0) (Ioi 0) := by
            intro y hy
            dsimp only
            have hy_pos : 0 < y := mem_Ioi.mp hy
            by_cases hy1 : y ≤ 1
            · rw [if_pos hy1]
              have hset : {ω' : Path N | y ≤ g (X x (i + 1) ω')} ∩ histAtom i ω =
                  {ω' : Path N | ω' ⟨i, hiN⟩ = true} ∩ histAtom i ω := by
                ext ω'
                simp only [mem_inter_iff, mem_ofPred_eq]
                constructor
                · rintro ⟨hyg, hha⟩
                  refine ⟨?_, hha⟩
                  rw [hg_val] at hyg
                  by_contra hne
                  have hfalse : ω' ⟨i, hiN⟩ = false := Bool.eq_false_iff.mpr hne
                  have hlev : lev (i + 1) ω' = k := by
                    rw [lev_succ hiN ω', lev_congr_histAtom le_rfl hha, heq, hfalse]; simp
                  rw [hlev, if_neg (by omega)] at hyg
                  linarith
                · rintro ⟨ht, hha⟩
                  refine ⟨?_, hha⟩
                  rw [hg_val, if_pos]
                  · exact hy1
                  · rw [lev_succ hiN ω', lev_congr_histAtom le_rfl hha, heq, ht]; simp
              have hc : cprob p {ω' | y ≤ g (X x (i + 1) ω')} (histAtom i ω) = p i k := by
                unfold cprob
                rw [hset]
                change cprob p {ω' | ω' ⟨i, hiN⟩ = true} (histAtom i ω) = p i k
                rw [cprob_step_true htree.2 hiN ω, heq]
              rw [hc, hXeq]
            · rw [if_neg hy1]
              have hempty : {ω' : Path N | y ≤ g (X x (i + 1) ω')} ∩ histAtom i ω = ∅ := by
                ext ω'
                simp only [mem_inter_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and,
                  hg_val]
                intro h _; split_ifs at h <;> linarith
              have hp0 : prob p (∅ : Set (Path N)) = 0 := by classical simp [prob]
              simp only [cprob, hempty, hp0, zero_div, hdist.2.2.1]
          rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_one_step]
        · rw [if_neg heq]
          have hlt : lev i ω + 1 ≤ k := by omega
          have hcongr : EqOn
              (fun y : ℝ => Ψ i (i + 1) (X x i ω)
                (cprob p {ω' | y ≤ g (X x (i + 1) ω')} (histAtom i ω)))
              (fun _ => (0 : ℝ)) (Ioi 0) := by
            intro y hy
            dsimp only
            have hy_pos : 0 < y := mem_Ioi.mp hy
            have hempty : {ω' : Path N | y ≤ g (X x (i + 1) ω')} ∩ histAtom i ω = ∅ := by
              ext ω'
              simp only [mem_inter_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
              intro hyg hha
              rw [hg_val, if_neg] at hyg
              · linarith
              · rw [lev_succ hiN ω', lev_congr_histAtom le_rfl hha]
                cases ω' ⟨i, hiN⟩ <;> simp <;> omega
            have hp0 : prob p (∅ : Set (Path N)) = 0 := by classical simp [prob]
            simp only [cprob, hempty, hp0, zero_div, hdist.2.2.1]
          rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_zero]
    -- Evaluate RHS = a * φ i (G i k) + (1 - a) * φ i (G i (k + 1))
    have hRHS : condE x p Ψ 0 i (condE x p Ψ i (i + 1) (fun ω' => g (X x (i + 1) ω'))) ω₀ =
        a * φ i (G N x p i k) + (1 - a) * φ i (G N x p i (k + 1)) := by
      change ∫ y in Ioi (0 : ℝ), Ψ 0 i (X x 0 ω₀)
        (cprob p {ω' | y ≤ condE x p Ψ i (i + 1) (fun ω'' => g (X x (i + 1) ω'')) ω'}
          (histAtom 0 ω₀)) = a * φ i (G N x p i k) + (1 - a) * φ i (G N x p i (k + 1))
      rw [hX0]
      have hcongr : EqOn
          (fun y : ℝ => Ψ 0 i (x 0 0)
            (cprob p {ω' | y ≤ condE x p Ψ i (i + 1) (fun ω'' => g (X x (i + 1) ω'')) ω'}
              (histAtom 0 ω₀)))
          (fun y : ℝ => if y ≤ a then φ i (G N x p i k)
            else if y ≤ 1 then φ i (G N x p i (k + 1)) else 0) (Ioi 0) := by
        intro y hy
        dsimp only
        have hy_pos : 0 < y := mem_Ioi.mp hy
        rw [hcprob0]
        by_cases hya : y ≤ a
        · rw [if_pos hya]
          have hset : {ω' : Path N |
              y ≤ condE x p Ψ i (i + 1) (fun ω'' => g (X x (i + 1) ω'')) ω'} =
              {ω' : Path N | k ≤ lev i ω'} := by
            ext ω'
            simp only [mem_ofPred_eq, hinner ω']
            split_ifs with h1 h2
            · exact ⟨fun _ => by omega, fun _ => le_trans hya (le_of_lt ha_bounds.2)⟩
            · exact ⟨fun _ => by omega, fun _ => hya⟩
            · exact ⟨fun h => absurd h (not_le.mpr hy_pos), fun h => absurd h (by omega)⟩
          rw [hset, ← G_eq_prob_lev htree (by omega) k]
          rw [hinit i hi_pos (by omega) _ (by
            rw [G_eq_prob_lev htree (by omega) k]; exact prob_mem_Icc htree.2 _)]
        · rw [if_neg hya]
          by_cases hy1 : y ≤ 1
          · rw [if_pos hy1]
            have hset : {ω' : Path N |
                y ≤ condE x p Ψ i (i + 1) (fun ω'' => g (X x (i + 1) ω'')) ω'} =
                {ω' : Path N | k + 1 ≤ lev i ω'} := by
              ext ω'
              simp only [mem_ofPred_eq, hinner ω']
              split_ifs with h1 h2
              · exact ⟨fun _ => h1, fun _ => hy1⟩
              · exact ⟨fun h => absurd h hya, fun h => by omega⟩
              · exact ⟨fun h => absurd h (not_le.mpr hy_pos), fun h => by omega⟩
            rw [hset, ← G_eq_prob_lev htree (by omega) (k + 1)]
            rw [hinit i hi_pos (by omega) _ (by
              rw [G_eq_prob_lev htree (by omega) (k + 1)]; exact prob_mem_Icc htree.2 _)]
          · rw [if_neg hy1]
            have hset : {ω' : Path N |
                y ≤ condE x p Ψ i (i + 1) (fun ω'' => g (X x (i + 1) ω'')) ω'} = ∅ := by
              ext ω'
              simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, hinner ω']
              split_ifs <;> linarith [ha_bounds.2]
            have hp0 : prob p (∅ : Set (Path N)) = 0 := by classical simp [prob]
            rw [hset, hp0, (hΨ 0 i hi_pos (by omega)).2 (x 0 0) |>.2.2.1]
      rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
        integral_two_step (le_of_lt ha_bounds.1) (le_of_lt ha_bounds.2)]
    -- Solve for a = qPlus N x p φ i k
    rw [hLHS, hRHS] at htc_eq
    have h314_ik := h314 i k hki hiN
    simp only [phiExt, hi0, Nat.succ_ne_zero, ↓reduceIte] at h314_ik
    have hden : 0 < φ i (G N x p i k) - φ i (G N x p i (k + 1)) := by linarith
    unfold qPlus
    simp only [phiExt, hi0, Nat.succ_ne_zero, ↓reduceIte]
    rw [eq_div_iff (ne_of_gt hden)]
    linarith
