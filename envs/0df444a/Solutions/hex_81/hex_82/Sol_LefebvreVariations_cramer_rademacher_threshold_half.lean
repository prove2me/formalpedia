-- Prove2me | solution 1 for LefebvreVariations.cramer_rademacher_threshold_half
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-12-01T16:51:15.50397+00:00
-- url     : https://prove2.me/submissions/4c4283e8-055e-4e1c-b1cb-f4d4ce8a50a3

import Mathlib

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology

section CramerRademacherHelpers

private lemma rademacher_binom_law
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hmeas : ∀ i, Measurable (X i))
    (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hp : P {ω | X 0 ω = 1} = 1 / 2) (hm : P {ω | X 0 ω = -1} = 1 / 2) :
    (∀ i, P {ω | X i ω ≠ 1 ∧ X i ω ≠ -1} = 0) ∧
    (∀ n k : ℕ, P {ω | (∑ i ∈ Finset.range n, X i ω) = (2 * (k : ℝ) - (n : ℝ))} =
      ((n.choose k : ℕ) : ENNReal) * (1 / 2 : ENNReal) ^ n) := by
  have hlaw_p : ∀ i, P {ω | X i ω = 1} = 1 / 2 := fun i => by
    have h1 := (hident i).measure_mem_eq (measurableSet_singleton (1 : ℝ))
    exact h1.trans hp
  have hlaw_m : ∀ i, P {ω | X i ω = -1} = 1 / 2 := fun i => by
    have h1 := (hident i).measure_mem_eq (measurableSet_singleton (-1 : ℝ))
    exact h1.trans hm
  have hlaw_other : ∀ i, P {ω | X i ω ≠ 1 ∧ X i ω ≠ -1} = 0 := fun i => by
    have hm1 : MeasurableSet {ω | X i ω = (1 : ℝ)} := hmeas i (measurableSet_singleton 1)
    have hm2 : MeasurableSet {ω | X i ω = (-1 : ℝ)} := hmeas i (measurableSet_singleton (-1))
    have h12 : P ({ω | X i ω = 1} ∪ {ω | X i ω = -1}) = 1 := by
      rw [measure_union (Set.disjoint_left.mpr fun ω h1 h2 => by
        change X i ω = 1 at h1; change X i ω = -1 at h2; linarith) hm2, hlaw_p i, hlaw_m i]
      exact ENNReal.add_halves 1
    have hcompl : {ω | X i ω ≠ 1 ∧ X i ω ≠ -1} = ({ω | X i ω = 1} ∪ {ω | X i ω = -1})ᶜ := by
      ext ω; simp
    rw [hcompl, prob_compl_eq_zero_iff (hm1.union hm2)]
    exact h12
  refine ⟨hlaw_other, ?_⟩
  intro n
  induction n with
  | zero =>
    intro k
    cases k with
    | zero => simp [measure_univ]
    | succ k =>
      have he : {ω : Ω | (∑ i ∈ Finset.range 0, X i ω) = 2 * ((k + 1 : ℕ) : ℝ) - ((0 : ℕ) : ℝ)} = ∅ := by
        ext ω
        simp only [Finset.sum_range_zero, Nat.cast_zero, sub_zero, Set.mem_empty_iff_false, iff_false]
        change (0 : ℝ) ≠ 2 * ((k + 1 : ℕ) : ℝ)
        positivity
      rw [he, measure_empty, Nat.choose_zero_succ]
      simp
  | succ n ih =>
    intro k
    set S : Ω → ℝ := fun ω => ∑ i ∈ Finset.range n, X i ω
    have hS_meas : Measurable S := Finset.measurable_sum _ fun i _ => hmeas i
    have hind : S ⟂ᵢ[P] X n := by
      have h := hindep.indepFun_sum_range_succ hmeas n
      convert h using 1; ext ω; simp [S]
    set target : ℝ := 2 * (k : ℝ) - ((n + 1 : ℕ) : ℝ)
    have hset_eq : {ω | (∑ i ∈ Finset.range (n + 1), X i ω) = target} =
        ({ω | S ω = target - 1} ∩ {ω | X n ω = 1}) ∪
        ({ω | S ω = target + 1} ∩ {ω | X n ω = -1}) ∪
        ({ω | S ω + X n ω = target} ∩ {ω | X n ω ≠ 1 ∧ X n ω ≠ -1}) := by
      ext ω
      simp only [Set.mem_union, Set.mem_inter_iff, Finset.sum_range_succ]
      change S ω + X n ω = target ↔
        ((S ω = target - 1 ∧ X n ω = 1) ∨ (S ω = target + 1 ∧ X n ω = -1)) ∨
        (S ω + X n ω = target ∧ (X n ω ≠ 1 ∧ X n ω ≠ -1))
      by_cases h1 : X n ω = 1
      · have h2 : X n ω ≠ -1 := by linarith
        constructor
        · intro h; left; left; exact ⟨by linarith, h1⟩
        · rintro ((⟨h, _⟩ | ⟨_, hb⟩) | ⟨_, hne, _⟩)
          · linarith
          · exact absurd hb h2
          · exact absurd h1 hne
      · by_cases h2 : X n ω = -1
        · constructor
          · intro h; left; right; exact ⟨by linarith, h2⟩
          · rintro ((⟨_, ha⟩ | ⟨h, _⟩) | ⟨_, _, hne⟩)
            · exact absurd ha h1
            · linarith
            · exact absurd h2 hne
        · constructor
          · intro h; right; exact ⟨h, h1, h2⟩
          · rintro ((⟨_, ha⟩ | ⟨_, hb⟩) | ⟨h, _⟩)
            · exact absurd ha h1
            · exact absurd hb h2
            · exact h
    have hnull : P ({ω | S ω + X n ω = target} ∩ {ω | X n ω ≠ 1 ∧ X n ω ≠ -1}) = 0 :=
      measure_mono_null Set.inter_subset_right (hlaw_other n)
    have hdisj1 : Disjoint ({ω | S ω = target - 1} ∩ {ω | X n ω = 1})
        ({ω | S ω = target + 1} ∩ {ω | X n ω = -1}) :=
      Set.disjoint_left.mpr fun ω h1 h2 => by
        have a : X n ω = 1 := h1.2; have b : X n ω = -1 := h2.2; linarith
    have hm1 : MeasurableSet ({ω | S ω = target - 1} ∩ {ω | X n ω = 1}) :=
      (hS_meas (measurableSet_singleton _)).inter (hmeas n (measurableSet_singleton _))
    have hm2 : MeasurableSet ({ω | S ω = target + 1} ∩ {ω | X n ω = -1}) :=
      (hS_meas (measurableSet_singleton _)).inter (hmeas n (measurableSet_singleton _))
    have hm3 : MeasurableSet ({ω | S ω + X n ω = target} ∩ {ω | X n ω ≠ 1 ∧ X n ω ≠ -1}) :=
      ((hS_meas.add (hmeas n)) (measurableSet_singleton _)).inter
        ((hmeas n (measurableSet_singleton 1)).compl.inter (hmeas n (measurableSet_singleton (-1))).compl)
    have hdisj2 : Disjoint (({ω | S ω = target - 1} ∩ {ω | X n ω = 1}) ∪
        ({ω | S ω = target + 1} ∩ {ω | X n ω = -1}))
        ({ω | S ω + X n ω = target} ∩ {ω | X n ω ≠ 1 ∧ X n ω ≠ -1}) :=
      Set.disjoint_left.mpr fun ω h1 h2 => by
        rcases h1 with ha | hb
        · exact h2.2.1 ha.2
        · exact h2.2.2 hb.2
    rw [hset_eq, measure_union hdisj2 hm3, hnull, add_zero, measure_union hdisj1 hm2]
    have hi1 : P ({ω | S ω = target - 1} ∩ {ω | X n ω = 1}) = P {ω | S ω = target - 1} * (1 / 2) := by
      rw [← hlaw_p n]
      exact hind.measure_inter_preimage_eq_mul _ _ (measurableSet_singleton _) (measurableSet_singleton _)
    have hi2 : P ({ω | S ω = target + 1} ∩ {ω | X n ω = -1}) = P {ω | S ω = target + 1} * (1 / 2) := by
      rw [← hlaw_m n]
      exact hind.measure_inter_preimage_eq_mul _ _ (measurableSet_singleton _) (measurableSet_singleton _)
    rw [hi1, hi2]
    have ht2 : target + 1 = 2 * (k : ℝ) - (n : ℝ) := by dsimp [target]; push_cast; ring
    rw [ht2, ih k]
    cases k with
    | zero =>
      have hneg : P {ω | S ω = target - 1} = 0 := by
        have hsub : {ω | S ω = target - 1} ⊆ ⋃ i ∈ Finset.range n, {ω | X i ω ≠ 1 ∧ X i ω ≠ -1} := by
          intro ω hω
          by_contra hnot
          simp only [Set.mem_iUnion, not_exists] at hnot
          have hge : -(n : ℝ) ≤ S ω := by
            have : -(n : ℝ) = ∑ _i ∈ Finset.range n, (-1 : ℝ) := by simp
            rw [this]
            refine Finset.sum_le_sum fun i hi => ?_
            have hi' := hnot i hi
            change ¬ (X i ω ≠ 1 ∧ X i ω ≠ -1) at hi'
            by_cases h1 : X i ω = 1
            · linarith
            · have h2 : X i ω = -1 := by tauto
              linarith
          have hval : S ω = -(n : ℝ) - 2 := by
            change S ω = target - 1 at hω; dsimp [target] at hω; push_cast at hω; linarith
          linarith
        have hbi : P (⋃ i ∈ Finset.range n, {ω | X i ω ≠ 1 ∧ X i ω ≠ -1}) = 0 :=
          le_antisymm ((measure_biUnion_finset_le _ _).trans (by simp [hlaw_other])) zero_le
        exact measure_mono_null hsub hbi
      rw [hneg, zero_mul, zero_add, Nat.choose_zero_right, Nat.choose_zero_right, pow_succ, mul_assoc]
    | succ k =>
      have ht1 : target - 1 = 2 * (k : ℝ) - (n : ℝ) := by dsimp [target]; push_cast; ring
      rw [ht1, ih k, Nat.choose_succ_succ, Nat.cast_add, add_mul, pow_succ]
      ring

private lemma max_choose_mul_pow_three (n : ℕ) (hn : 4 ≤ n) :
    let m : ℕ := (3 * n + 3) / 4
    ∀ k ∈ Finset.range (n + 1),
      (n.choose k : ℝ) * (3 : ℝ) ^ k ≤ 4 * ((n.choose m : ℝ) * (3 : ℝ) ^ m) := by
  intro m k hk
  set p : ℕ := (3 * n + 2) / 4
  have hp_le_n : p ≤ n := by omega
  have hinc : ∀ j : ℕ, j < p → (n.choose j : ℝ) * (3 : ℝ) ^ j ≤ (n.choose (j + 1) : ℝ) * (3 : ℝ) ^ (j + 1) := by
    intro j hj
    have hstep : (j + 1) * n.choose (j + 1) = (n - j) * n.choose j := by
      have := Nat.choose_succ_right_eq n j; linarith
    have hstep_r : ((j + 1 : ℕ) : ℝ) * (n.choose (j + 1) : ℝ) = ((n - j : ℕ) : ℝ) * (n.choose j : ℝ) := by
      exact_mod_cast hstep
    have hratio : ((j + 1 : ℕ) : ℝ) ≤ 3 * ((n - j : ℕ) : ℝ) := by
      have : j + 1 ≤ 3 * (n - j) := by omega
      exact_mod_cast this
    have hnj_pos : (0 : ℝ) < ((n - j : ℕ) : ℝ) := by
      have : 0 < n - j := by omega
      exact_mod_cast this
    have hmul_le : ((n - j : ℕ) : ℝ) * (n.choose j : ℝ) ≤ ((n - j : ℕ) : ℝ) * (3 * (n.choose (j + 1) : ℝ)) := by
      nlinarith [Nat.cast_nonneg (α := ℝ) (n.choose (j + 1))]
    have hC : (n.choose j : ℝ) ≤ 3 * (n.choose (j + 1) : ℝ) := le_of_mul_le_mul_left hmul_le hnj_pos
    calc (n.choose j : ℝ) * (3 : ℝ) ^ j ≤ (3 * (n.choose (j + 1) : ℝ)) * (3 : ℝ) ^ j :=
          mul_le_mul_of_nonneg_right hC (by positivity)
      _ = (n.choose (j + 1) : ℝ) * (3 : ℝ) ^ (j + 1) := by rw [pow_succ]; ring
  have hdec : ∀ j : ℕ, p ≤ j → j < n → (n.choose (j + 1) : ℝ) * (3 : ℝ) ^ (j + 1) ≤ (n.choose j : ℝ) * (3 : ℝ) ^ j := by
    intro j hjp hjn
    have hstep : (j + 1) * n.choose (j + 1) = (n - j) * n.choose j := by
      have := Nat.choose_succ_right_eq n j; linarith
    have hstep_r : ((j + 1 : ℕ) : ℝ) * (n.choose (j + 1) : ℝ) = ((n - j : ℕ) : ℝ) * (n.choose j : ℝ) := by
      exact_mod_cast hstep
    have hratio : 3 * ((n - j : ℕ) : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by
      have : 3 * (n - j) ≤ j + 1 := by omega
      exact_mod_cast this
    have hj1_pos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
    have hmul_le : ((j + 1 : ℕ) : ℝ) * (3 * (n.choose (j + 1) : ℝ)) ≤ ((j + 1 : ℕ) : ℝ) * (n.choose j : ℝ) := by
      nlinarith [Nat.cast_nonneg (α := ℝ) (n.choose j)]
    have hC : 3 * (n.choose (j + 1) : ℝ) ≤ (n.choose j : ℝ) := le_of_mul_le_mul_left hmul_le hj1_pos
    calc (n.choose (j + 1) : ℝ) * (3 : ℝ) ^ (j + 1) = (3 * (n.choose (j + 1) : ℝ)) * (3 : ℝ) ^ j := by
          rw [pow_succ]; ring
      _ ≤ (n.choose j : ℝ) * (3 : ℝ) ^ j := mul_le_mul_of_nonneg_right hC (by positivity)
  have hle_p : ∀ r ≤ n, (n.choose r : ℝ) * (3 : ℝ) ^ r ≤ (n.choose p : ℝ) * (3 : ℝ) ^ p := by
    intro r hr
    by_cases hrp : r ≤ p
    · have hup : ∀ d, r + d ≤ p → (n.choose r : ℝ) * 3 ^ r ≤ (n.choose (r + d) : ℝ) * 3 ^ (r + d) := by
        intro d hd; induction d with
        | zero => simp
        | succ d ihd => exact (ihd (by omega)).trans (hinc (r + d) (by omega))
      have h := hup (p - r) (by omega)
      rwa [show r + (p - r) = p by omega] at h
    · have hdn : ∀ d, p + d ≤ n → (n.choose (p + d) : ℝ) * 3 ^ (p + d) ≤ (n.choose p : ℝ) * 3 ^ p := by
        intro d hd; induction d with
        | zero => simp
        | succ d ihd => exact (hdec (p + d) (by omega) (by omega)).trans (ihd (by omega))
      have h := hdn (r - p) (by omega)
      rwa [show p + (r - p) = r by omega] at h
  have hp_le_4m : (n.choose p : ℝ) * (3 : ℝ) ^ p ≤ 4 * ((n.choose m : ℝ) * (3 : ℝ) ^ m) := by
    by_cases hpm : p = m
    · rw [hpm]; linarith [show 0 ≤ (n.choose m : ℝ) * (3 : ℝ) ^ m by positivity]
    · have hpm1 : m = p + 1 := by omega
      have hp_lt_n : p < n := by omega
      have hstep : (p + 1) * n.choose (p + 1) = (n - p) * n.choose p := by
        have := Nat.choose_succ_right_eq n p; linarith
      have hstep_r : ((p + 1 : ℕ) : ℝ) * (n.choose (p + 1) : ℝ) = ((n - p : ℕ) : ℝ) * (n.choose p : ℝ) := by
        exact_mod_cast hstep
      have h4 : p + 1 ≤ 12 * (n - p) := by omega
      have h4r : ((p + 1 : ℕ) : ℝ) ≤ 12 * ((n - p : ℕ) : ℝ) := by exact_mod_cast h4
      have hnp_pos : (0 : ℝ) < ((n - p : ℕ) : ℝ) := by
        have : 0 < n - p := by omega
        exact_mod_cast this
      have hmul_le : ((n - p : ℕ) : ℝ) * (n.choose p : ℝ) ≤ ((n - p : ℕ) : ℝ) * (12 * (n.choose (p + 1) : ℝ)) := by
        nlinarith [Nat.cast_nonneg (α := ℝ) (n.choose (p + 1))]
      have hC : (n.choose p : ℝ) ≤ 12 * (n.choose (p + 1) : ℝ) := le_of_mul_le_mul_left hmul_le hnp_pos
      rw [hpm1, pow_succ]
      calc (n.choose p : ℝ) * (3 : ℝ) ^ p ≤ (12 * (n.choose (p + 1) : ℝ)) * (3 : ℝ) ^ p :=
            mul_le_mul_of_nonneg_right hC (by positivity)
        _ = 4 * ((n.choose (p + 1) : ℝ) * ((3 : ℝ) ^ p * 3)) := by ring
  exact (hle_p k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))).trans hp_le_4m

end CramerRademacherHelpers

theorem solution
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hmeas : ∀ i, Measurable (X i))
    (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hp : P {ω | X 0 ω = 1} = 1 / 2) (hm : P {ω | X 0 ω = -1} = 1 / 2) :
    Tendsto
      (fun n : ℕ => (1 / (n : ℝ)) *
        Real.log ((P {ω | (n : ℝ) * (1 / 2 : ℝ) ≤ ∑ i ∈ Finset.range n, X i ω}).toReal))
      atTop (𝓝 (-((3 / 4) * Real.log (3 / 2) + (1 / 4) * Real.log (1 / 2)))) := by
  obtain ⟨hlaw_other, hbinom⟩ := rademacher_binom_law hmeas hindep hident hp hm
  have htail_eq : ∀ n : ℕ,
      (P {ω | (n : ℝ) * (1 / 2 : ℝ) ≤ ∑ i ∈ Finset.range n, X i ω}).toReal =
        ∑ k ∈ (Finset.range (n + 1)).filter (fun k => 3 * n ≤ 4 * k),
          ((n.choose k : ℝ) * (1 / 2 : ℝ) ^ n) := by
    intro n
    set E_bad := ⋃ i ∈ Finset.range n, {ω | X i ω ≠ 1 ∧ X i ω ≠ -1}
    have hbad : P E_bad = 0 :=
      le_antisymm ((measure_biUnion_finset_le _ _).trans (by simp [hlaw_other])) zero_le
    set Fset := (Finset.range (n + 1)).filter (fun k => 3 * n ≤ 4 * k)
    have hpart : P {ω | (n : ℝ) * (1 / 2 : ℝ) ≤ ∑ i ∈ Finset.range n, X i ω} =
        ∑ k ∈ Fset, P {ω | (∑ i ∈ Finset.range n, X i ω) = 2 * (k : ℝ) - (n : ℝ)} := by
      have hsymm : {ω | (n : ℝ) * (1 / 2 : ℝ) ≤ ∑ i ∈ Finset.range n, X i ω} \ E_bad =
          (⋃ k ∈ Fset, {ω | (∑ i ∈ Finset.range n, X i ω) = 2 * (k : ℝ) - (n : ℝ)}) \ E_bad := by
        ext ω
        simp only [Set.mem_sdiff, Set.mem_iUnion]
        refine and_congr_left fun hgood => ?_
        have hpm : ∀ i ∈ Finset.range n, X i ω = 1 ∨ X i ω = -1 := fun i hi => by
          by_contra hnot; push Not at hnot
          exact hgood (Set.mem_biUnion hi hnot)
        set k : ℕ := ((Finset.range n).filter (fun i => X i ω = 1)).card
        have hk_le : k ≤ n := (Finset.card_filter_le _ _).trans (by simp)
        have hsum_eq : ∑ i ∈ Finset.range n, X i ω = 2 * (k : ℝ) - (n : ℝ) := by
          rw [← Finset.sum_filter_add_sum_filter_not (Finset.range n) (fun i => X i ω = 1)]
          have h1 : ∑ i ∈ (Finset.range n).filter (fun i => X i ω = 1), X i ω = (k : ℝ) := by
            trans ∑ _i ∈ (Finset.range n).filter (fun i => X i ω = 1), (1 : ℝ)
            · refine Finset.sum_congr rfl fun i hi => (Finset.mem_filter.mp hi).2
            · simp [k]
          have h2 : ∑ i ∈ (Finset.range n).filter (fun i => ¬ X i ω = 1), X i ω = -((n - k : ℕ) : ℝ) := by
            trans ∑ _i ∈ (Finset.range n).filter (fun i => ¬ X i ω = 1), (-1 : ℝ)
            · refine Finset.sum_congr rfl fun i hi => by
                have hmem := Finset.mem_filter.mp hi
                rcases hpm i hmem.1 with h | h
                · exact absurd h hmem.2
                · exact h
            · simp only [Finset.sum_const, nsmul_eq_mul, mul_neg, mul_one]
              have hcard := Finset.sum_filter_add_sum_filter_not (Finset.range n) (fun i => X i ω = 1) (fun _ => (1 : ℕ))
              simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_range] at hcard
              have hcard' : ((Finset.range n).filter (fun i => ¬ X i ω = 1)).card = n - k := by dsimp [k]; omega
              rw [hcard']
          rw [h1, h2, Nat.cast_sub hk_le]; ring
        change (n : ℝ) * (1 / 2 : ℝ) ≤ ∑ i ∈ Finset.range n, X i ω ↔ _
        rw [hsum_eq]
        constructor
        · intro hge
          refine ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩, ?_⟩
          · have : (3 * n : ℝ) ≤ (4 * k : ℝ) := by linarith
            exact_mod_cast this
          · exact hsum_eq
        · rintro ⟨k', hk', heq⟩
          have hk'_ge : 3 * n ≤ 4 * k' := (Finset.mem_filter.mp hk').2
          have : (3 * n : ℝ) ≤ (4 * k' : ℝ) := by exact_mod_cast hk'_ge
          change (∑ i ∈ Finset.range n, X i ω) = 2 * (k' : ℝ) - (n : ℝ) at heq
          rw [hsum_eq] at heq
          linarith
      have heq1 : P {ω | (n : ℝ) * (1 / 2 : ℝ) ≤ ∑ i ∈ Finset.range n, X i ω} =
          P ({ω | (n : ℝ) * (1 / 2 : ℝ) ≤ ∑ i ∈ Finset.range n, X i ω} \ E_bad) :=
        (measure_sdiff_null hbad).symm
      have heq2 : P (⋃ k ∈ Fset, {ω | (∑ i ∈ Finset.range n, X i ω) = 2 * (k : ℝ) - (n : ℝ)}) =
          P ((⋃ k ∈ Fset, {ω | (∑ i ∈ Finset.range n, X i ω) = 2 * (k : ℝ) - (n : ℝ)}) \ E_bad) :=
        (measure_sdiff_null hbad).symm
      rw [heq1, hsymm, ← heq2, measure_biUnion_finset]
      · intro a _ b _ hab
        exact Set.disjoint_left.mpr fun ω ha hb => by
          change (∑ i ∈ Finset.range n, X i ω) = _ at ha hb
          have : (a : ℝ) = (b : ℝ) := by linarith
          exact hab (Nat.cast_injective this)
      · intro k _
        exact (Finset.measurable_sum _ fun i _ => hmeas i) (measurableSet_singleton _)
    rw [hpart]
    simp_rw [hbinom n]
    rw [ENNReal.toReal_sum (fun _ _ => ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
      (ENNReal.pow_ne_top (by rw [one_div]; exact ENNReal.inv_ne_top.mpr (by norm_num))))]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_pow]
    norm_num
  set L : ℝ := -((3 / 4) * Real.log (3 / 2) + (1 / 4) * Real.log (1 / 2))
  have hL_eq : L = Real.log 2 - (3 / 4 : ℝ) * Real.log 3 := by
    dsimp [L]
    rw [Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num), Real.log_one]
    ring
  have hlog_div : Tendsto (fun n : ℕ => Real.log ((4 * (n + 1) : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
    have h1 := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
      (tendsto_natCast_atTop_atTop.comp (Filter.tendsto_atTop_atTop_of_monotone (fun a b hab => by omega) (fun b => ⟨b, by omega⟩) :
        Tendsto (fun n : ℕ => 4 * (n + 1)) atTop atTop))
    have h2 : Tendsto (fun n : ℕ => ((4 * (n + 1) : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 4) := by
      have hinv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
      have ht : Tendsto (fun n : ℕ => 4 + 4 * (n : ℝ)⁻¹) atTop (𝓝 4) := by
        simpa using (tendsto_const_nhds (x := (4 : ℝ))).add (hinv.const_mul 4)
      refine ht.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0 : (n : ℝ) ≠ 0 := by positivity
      push_cast; field_simp [hn0]
    have hm := h1.mul h2
    simp only [zero_mul] at hm
    refine hm.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    dsimp only [Function.comp_apply]
    have hpos : ((4 * (n + 1) : ℕ) : ℝ) ≠ 0 := by positivity
    simp only [pow_one, one_mul, add_zero]
    field_simp [hpos]
  have hinv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hlow_tend : Tendsto (fun n : ℕ =>
      L - (3 / 4 : ℝ) * Real.log 3 * (n : ℝ)⁻¹ - Real.log ((4 * (n + 1) : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 L) := by
    simpa using ((tendsto_const_nhds (x := L)).sub (hinv.const_mul ((3 / 4 : ℝ) * Real.log 3))).sub hlog_div
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_tend tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 4] with n hn
    rw [htail_eq n]
    set m : ℕ := (3 * n + 3) / 4
    have hm_le_n : m ≤ n := by omega
    have hm_ge : 3 * n ≤ 4 * m := by omega
    have hm_le_hi : 4 * m ≤ 3 * n + 3 := by omega
    have hm_mem : m ∈ (Finset.range (n + 1)).filter (fun k => 3 * n ≤ 4 * k) :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hm_ge⟩
    have hsingle : (n.choose m : ℝ) * (1 / 2 : ℝ) ^ n ≤
        ∑ k ∈ (Finset.range (n + 1)).filter (fun k => 3 * n ≤ 4 * k), ((n.choose k : ℝ) * (1 / 2 : ℝ) ^ n) :=
      Finset.single_le_sum (f := fun k => (n.choose k : ℝ) * (1 / 2 : ℝ) ^ n)
        (fun _ _ => by positivity) hm_mem
    have hT_le := max_choose_mul_pow_three n hn
    have h4n : (4 : ℝ) ^ n ≤ ((4 * (n + 1) : ℕ) : ℝ) * ((n.choose m : ℝ) * (3 : ℝ) ^ m) := by
      have hbin : (4 : ℝ) ^ n = ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * (3 : ℝ) ^ k := by
        have := add_pow (3 : ℝ) (1 : ℝ) n
        simp only [one_pow, mul_one, show (3 : ℝ) + 1 = 4 by norm_num] at this
        rw [this]; refine Finset.sum_congr rfl fun k _ => by ring
      rw [hbin]
      calc ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * (3 : ℝ) ^ k
          ≤ ∑ _k ∈ Finset.range (n + 1), (4 * ((n.choose m : ℝ) * (3 : ℝ) ^ m)) :=
            Finset.sum_le_sum hT_le
        _ = ((4 * (n + 1) : ℕ) : ℝ) * ((n.choose m : ℝ) * (3 : ℝ) ^ m) := by
            simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
    have hlow_prob : (2 : ℝ) ^ n / (((4 * (n + 1) : ℕ) : ℝ) * (3 : ℝ) ^ m) ≤
        ∑ k ∈ (Finset.range (n + 1)).filter (fun k => 3 * n ≤ 4 * k), ((n.choose k : ℝ) * (1 / 2 : ℝ) ^ n) := by
      have h1 : (2 : ℝ) ^ n / (((4 * (n + 1) : ℕ) : ℝ) * (3 : ℝ) ^ m) ≤ (n.choose m : ℝ) * (1 / 2 : ℝ) ^ n := by
        rw [div_le_iff₀ (by positivity)]
        have h4eq : (4 : ℝ) ^ n * (1 / 2 : ℝ) ^ n = (2 : ℝ) ^ n := by rw [← mul_pow]; norm_num
        have hm2 := mul_le_mul_of_nonneg_right h4n (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n)
        rw [h4eq] at hm2
        linarith
      exact h1.trans hsingle
    have hlog_le := Real.log_le_log (by positivity) hlow_prob
    have hlog_lhs : Real.log ((2 : ℝ) ^ n / (((4 * (n + 1) : ℕ) : ℝ) * (3 : ℝ) ^ m)) =
        (n : ℝ) * Real.log 2 - (m : ℝ) * Real.log 3 - Real.log ((4 * (n + 1) : ℕ) : ℝ) := by
      rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
        Real.log_pow, Real.log_pow]
      ring
    rw [hlog_lhs] at hlog_le
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hmul := mul_le_mul_of_nonneg_left hlog_le (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ))
    have hm_r : (m : ℝ) ≤ (3 * (n : ℝ) + 3) / 4 := by
      have : (4 * m : ℝ) ≤ (3 * n + 3 : ℝ) := by exact_mod_cast hm_le_hi
      linarith
    have hlog3_nn : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
    have halg : (1 / (n : ℝ)) * ((n : ℝ) * Real.log 2 - (m : ℝ) * Real.log 3 - Real.log ((4 * (n + 1) : ℕ) : ℝ)) ≥
        L - (3 / 4 : ℝ) * Real.log 3 * (n : ℝ)⁻¹ - Real.log ((4 * (n + 1) : ℕ) : ℝ) / (n : ℝ) := by
      rw [hL_eq]
      have h1 : (m : ℝ) * Real.log 3 ≤ ((3 * (n : ℝ) + 3) / 4) * Real.log 3 :=
        mul_le_mul_of_nonneg_right hm_r hlog3_nn
      have h2 := mul_le_mul_of_nonneg_left (by linarith :
        (n : ℝ) * Real.log 2 - ((3 * (n : ℝ) + 3) / 4) * Real.log 3 - Real.log ((4 * (n + 1) : ℕ) : ℝ) ≤
        (n : ℝ) * Real.log 2 - (m : ℝ) * Real.log 3 - Real.log ((4 * (n + 1) : ℕ) : ℝ))
        (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ))
      have h3 : (1 / (n : ℝ)) * ((n : ℝ) * Real.log 2 - ((3 * (n : ℝ) + 3) / 4) * Real.log 3 -
          Real.log ((4 * (n + 1) : ℕ) : ℝ)) =
          Real.log 2 - (3 / 4 : ℝ) * Real.log 3 - (3 / 4 : ℝ) * Real.log 3 * (n : ℝ)⁻¹ -
          Real.log ((4 * (n + 1) : ℕ) : ℝ) / (n : ℝ) := by
        field_simp [hn_pos.ne']; ring
      linarith
    linarith
  · filter_upwards [eventually_ge_atTop 4] with n hn
    rw [htail_eq n]
    set m : ℕ := (3 * n + 3) / 4
    have hm_le_n : m ≤ n := by omega
    have hm_ge : 3 * n ≤ 4 * m := by omega
    have hprob_pos : 0 < ∑ k ∈ (Finset.range (n + 1)).filter (fun k => 3 * n ≤ 4 * k),
        ((n.choose k : ℝ) * (1 / 2 : ℝ) ^ n) := by
      have hm_mem : m ∈ (Finset.range (n + 1)).filter (fun k => 3 * n ≤ 4 * k) :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hm_ge⟩
      have hpos_m : 0 < (n.choose m : ℝ) * (1 / 2 : ℝ) ^ n := by
        have hc : 0 < n.choose m := Nat.choose_pos hm_le_n
        positivity
      exact lt_of_lt_of_le hpos_m
        (Finset.single_le_sum (f := fun k => (n.choose k : ℝ) * (1 / 2 : ℝ) ^ n)
          (fun _ _ => by positivity) hm_mem)
    have hchernoff : ∑ k ∈ (Finset.range (n + 1)).filter (fun k => 3 * n ≤ 4 * k),
        ((n.choose k : ℝ) * (1 / 2 : ℝ) ^ n) ≤ (2 : ℝ) ^ n / (3 : ℝ) ^ m := by
      have hbin : (4 : ℝ) ^ n = ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * (3 : ℝ) ^ k := by
        have := add_pow (3 : ℝ) (1 : ℝ) n
        simp only [one_pow, mul_one, show (3 : ℝ) + 1 = 4 by norm_num] at this
        rw [this]; refine Finset.sum_congr rfl fun k _ => by ring
      have hsub : ∑ k ∈ (Finset.range (n + 1)).filter (fun k => 3 * n ≤ 4 * k), (n.choose k : ℝ) * (3 : ℝ) ^ m ≤
          ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * (3 : ℝ) ^ k := by
        calc ∑ k ∈ (Finset.range (n + 1)).filter (fun k => 3 * n ≤ 4 * k), (n.choose k : ℝ) * (3 : ℝ) ^ m
            ≤ ∑ k ∈ (Finset.range (n + 1)).filter (fun k => 3 * n ≤ 4 * k), (n.choose k : ℝ) * (3 : ℝ) ^ k := by
              refine Finset.sum_le_sum fun k hk => ?_
              have hk_ge : m ≤ k := by
                have := (Finset.mem_filter.mp hk).2; omega
              exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hk_ge) (Nat.cast_nonneg _)
          _ ≤ ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * (3 : ℝ) ^ k :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
      rw [← Finset.sum_mul, ← hbin] at hsub
      rw [le_div_iff₀ (by positivity), Finset.sum_mul]
      have h1 : ∑ k ∈ (Finset.range (n + 1)).filter (fun k => 3 * n ≤ 4 * k),
          ((n.choose k : ℝ) * (1 / 2 : ℝ) ^ n * (3 : ℝ) ^ m) =
          (∑ k ∈ (Finset.range (n + 1)).filter (fun k => 3 * n ≤ 4 * k), (n.choose k : ℝ)) * (3 : ℝ) ^ m * (1 / 2 : ℝ) ^ n := by
        rw [Finset.sum_mul, Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => by ring
      rw [h1]
      have hm2 := mul_le_mul_of_nonneg_right hsub (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n)
      have h4eq : (4 : ℝ) ^ n * (1 / 2 : ℝ) ^ n = (2 : ℝ) ^ n := by rw [← mul_pow]; norm_num
      linarith
    have hlog_le := Real.log_le_log hprob_pos hchernoff
    rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow] at hlog_le
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hmul := mul_le_mul_of_nonneg_left hlog_le (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ))
    have hm_r : (3 * (n : ℝ)) / 4 ≤ (m : ℝ) := by
      have : (3 * n : ℝ) ≤ (4 * m : ℝ) := by exact_mod_cast hm_ge
      linarith
    have hlog3_nn : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
    have h2 : (1 / (n : ℝ)) * ((n : ℝ) * Real.log 2 - (m : ℝ) * Real.log 3) ≤ L := by
      rw [hL_eq]
      have h1 : (3 * (n : ℝ)) / 4 * Real.log 3 ≤ (m : ℝ) * Real.log 3 :=
        mul_le_mul_of_nonneg_right hm_r hlog3_nn
      have h3 := mul_le_mul_of_nonneg_left (by linarith :
        (n : ℝ) * Real.log 2 - (m : ℝ) * Real.log 3 ≤ (n : ℝ) * Real.log 2 - (3 * (n : ℝ)) / 4 * Real.log 3)
        (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ))
      have h4 : (1 / (n : ℝ)) * ((n : ℝ) * Real.log 2 - (3 * (n : ℝ)) / 4 * Real.log 3) =
          Real.log 2 - (3 / 4 : ℝ) * Real.log 3 := by
        field_simp [hn_pos.ne']
      linarith
    linarith
