-- Prove2me | solution 1 for CyclicForrelation.Even.tight_nonadaptive_complexity
-- status  : ACCEPTED   (prove)
-- author  : @Yuxin
-- created : 2026-11-27T16:28:56.8408+00:00
-- url     : https://prove2.me/submissions/71a1a4ff-aff2-4d8a-b969-0d76388dad34

import Theorems.hex_fb.hex_cd.Thm_CyclicForrelation_Even_nonadaptive_lower_bound
import Theorems.hex_b3.hex_6e.Thm_CyclicForrelation_Even_single_run_sampling_estimate
import Definitions.hex_78.hex_d0.Def_CyclicForrelation_Even_complexity
import Definitions.hex_8f.hex_4b.Def_CyclicForrelation_Even_sampling

open CyclicForrelation.Even

theorem solution (n m : ℕ) (hm : 2 ≤ m) (ε : ℝ)
    (hε : 0 < ε) (hε1 : ε < 1) :
    (m : ℝ) / 48 * evenScale n m ε ≤ (nonadaptiveComplexity n (2 * m) ε : ℝ) ∧
    (nonadaptiveComplexity n (2 * m) ε : ℝ) ≤ 34 * (m : ℝ) * evenScale n m ε := by
  refine ⟨nonadaptive_lower_bound n m hm ε hε hε1, ?_⟩
  -- The least cost is below every achievable cost.
  have hle : ∀ q : ℕ, Achievable n (2 * m) ε (2 / 3) q →
      nonadaptiveComplexity n (2 * m) ε ≤ q := by
    intro q hq
    classical
    unfold nonadaptiveComplexity
    split_ifs with h0
    · convert Nat.find_min' (achievable_nonempty n (2 * m) ε h0) hq
    · exact absurd hε.le h0
  -- Elementary real facts.
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have hm0' : (m : ℝ) ≠ 0 := ne_of_gt hm0
  have hN1 : (1 : ℝ) ≤ (cubeSize n : ℝ) := by
    have h : 1 ≤ cubeSize n := by
      first
        | exact Nat.one_le_two_pow
        | exact Nat.two_pow_pos n
        | (unfold cubeSize; exact Nat.one_le_two_pow)
    exact_mod_cast h
  -- With k = 2m the sampling scale is the second branch of evenScale.
  have hs : samplingScale n (2 * m) ε =
      (cubeSize n : ℝ) ^ (1 - 1 / (m : ℝ)) * ε ^ (-2 / (m : ℝ)) := by
    have h1 : (1 : ℝ) - 2 / ((2 * m : ℕ) : ℝ) = 1 - 1 / (m : ℝ) := by
      push_cast
      field_simp
      try ring
    have h2 : (-4 : ℝ) / ((2 * m : ℕ) : ℝ) = -2 / (m : ℝ) := by
      push_cast
      field_simp
      try ring
    show (cubeSize n : ℝ) ^ (1 - 2 / ((2 * m : ℕ) : ℝ)) * ε ^ (-4 / ((2 * m : ℕ) : ℝ)) = _
    rw [h1, h2]
  have hexp1 : (0 : ℝ) ≤ 1 - 1 / (m : ℝ) := by
    have h : 1 / (m : ℝ) ≤ 1 := by
      rw [div_le_iff₀ hm0]
      linarith
    linarith
  have hexp2 : (-2 : ℝ) / (m : ℝ) ≤ 0 := by
    rw [div_le_iff₀ hm0]
    linarith
  have hA : (1 : ℝ) ≤ (cubeSize n : ℝ) ^ (1 - 1 / (m : ℝ)) := Real.one_le_rpow hN1 hexp1
  have hB : (1 : ℝ) ≤ ε ^ (-2 / (m : ℝ)) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hε hε1.le hexp2
  set s : ℝ := (cubeSize n : ℝ) ^ (1 - 1 / (m : ℝ)) * ε ^ (-2 / (m : ℝ)) with hs_def
  have hs1 : (1 : ℝ) ≤ s := one_le_mul_of_one_le_of_one_le hA hB
  -- The ceiling q₀ = ⌈16 s⌉ satisfies 16 s ≤ q₀ < 16 s + 1 ≤ 17 s.
  have hq0lo : 16 * s ≤ (⌈16 * samplingScale n (2 * m) ε⌉₊ : ℝ) := by
    rw [hs]
    exact Nat.le_ceil _
  have hq0hi : (⌈16 * samplingScale n (2 * m) ε⌉₊ : ℝ) < 16 * s + 1 := by
    rw [hs]
    exact Nat.ceil_lt_add_one (by linarith)
  have hE : evenScale n m ε = min (cubeSize n : ℝ) s := rfl
  rw [hE]
  by_cases hcase : ⌈16 * samplingScale n (2 * m) ε⌉₊ < cubeSize n
  · -- Sampling branch: one run of estimator (28) with q₀ samples per oracle.
    have hest := single_run_sampling_estimate n (2 * m) (by omega) (even_two_mul m) ε hε hε1 hcase
    have hach : Achievable n (2 * m) ε (2 / 3) (2 * m * ⌈16 * samplingScale n (2 * m) ε⌉₊) := by
      refine ⟨samplingAlgorithm n (2 * m) ⌈16 * samplingScale n (2 * m) ε⌉₊, ?_, ?_⟩
      · intro x
        first
          | exact (sampleQueries_length (n := n) (k := 2 * m)
              (q := ⌈16 * samplingScale n (2 * m) ε⌉₊) x).le
          | simp [samplingAlgorithm]
      · intro f
        refine ⟨(hest f).1, le_trans ?_ (hest f).2⟩
        exact ENNReal.ofReal_le_ofReal (by norm_num)
    have hc := hle _ hach
    have hcR : (nonadaptiveComplexity n (2 * m) ε : ℝ) ≤
        2 * (m : ℝ) * (⌈16 * samplingScale n (2 * m) ε⌉₊ : ℝ) := by
      exact_mod_cast hc
    have hqN : (⌈16 * samplingScale n (2 * m) ε⌉₊ : ℝ) < (cubeSize n : ℝ) := by
      exact_mod_cast hcase
    have hsN : s < (cubeSize n : ℝ) := by linarith
    rw [min_eq_right hsN.le]
    have h17 : (⌈16 * samplingScale n (2 * m) ε⌉₊ : ℝ) ≤ 17 * s := by linarith
    have hmul := mul_le_mul_of_nonneg_left h17 (by linarith : (0 : ℝ) ≤ 2 * m)
    first
      | linarith
      | nlinarith
  · -- Exhaustive branch: query all 2m·N values.
    have hex : Achievable n (2 * m) ε (2 / 3) (Fintype.card (Fin (2 * m) × Cube n)) :=
      ⟨exhaustiveAlgorithm (traceTarget n (2 * m)),
        exhaustive_feasible (traceTarget n (2 * m)) ε (2 / 3) hε.le (by norm_num)⟩
    have hcard : Fintype.card (Fin (2 * m) × Cube n) = 2 * m * cubeSize n := by
      first
        | (simp [Fintype.card_prod, Fintype.card_fun, ZMod.card, cubeSize]; done)
        | (simp [cubeSize]; done)
        | (rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fun, Fintype.card_fin,
            ZMod.card]; rfl)
    have hc := hle _ hex
    rw [hcard] at hc
    have hcR : (nonadaptiveComplexity n (2 * m) ε : ℝ) ≤ 2 * (m : ℝ) * (cubeSize n : ℝ) := by
      exact_mod_cast hc
    have hNq : (cubeSize n : ℝ) ≤ (⌈16 * samplingScale n (2 * m) ε⌉₊ : ℝ) := by
      exact_mod_cast (not_lt.mp hcase)
    have hN17 : (cubeSize n : ℝ) ≤ 17 * min (cubeSize n : ℝ) s := by
      have h1 : (cubeSize n : ℝ) / 17 ≤ (cubeSize n : ℝ) := by linarith
      have h2 : (cubeSize n : ℝ) / 17 ≤ s := by linarith
      have h3 := le_min h1 h2
      linarith
    have hmul := mul_le_mul_of_nonneg_left hN17 (by linarith : (0 : ℝ) ≤ 2 * m)
    first
      | linarith
      | nlinarith
