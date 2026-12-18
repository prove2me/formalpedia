-- Prove2me | solution 1 for CarbonPricingTraffic.theorem_5_2_hadamard_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T01:11:25.300828+00:00
-- url     : https://prove2.me/submissions/c109f525-fc01-461a-8ea9-3f7fc9fa4176

import Mathlib

theorem solution (η : ℕ) (μ : ℝ) (hμ : 0 ≤ μ) (A : Matrix (Fin η) (Fin η) ℝ)
    (hA : ∀ i j, |A i j| ≤ μ) :
    |A.det| ≤ ∏ j, Real.sqrt (∑ i, A i j ^ 2) ∧
    (∀ j, Real.sqrt (∑ i, A i j ^ 2) ≤ η * μ) ∧
    |A.det| ≤ ((η : ℝ) * μ) ^ η := by
  haveI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin η)) = η) := ⟨finrank_euclideanSpace_fin⟩
  set b := EuclideanSpace.basisFun (Fin η) ℝ with hb
  set v : Fin η → EuclideanSpace ℝ (Fin η) := fun j => WithLp.toLp 2 (fun i => A i j) with hv
  set o : Orientation ℝ (EuclideanSpace ℝ (Fin η)) (Fin η) := b.toBasis.orientation with ho
  have hdet : b.toBasis.det v = A.det := by
    rw [Module.Basis.det_apply]
    congr 1
  have hnorm : ∀ j, ‖v j‖ = Real.sqrt (∑ i, A i j ^ 2) := by
    intro j
    rw [EuclideanSpace.norm_eq]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [hv, Real.norm_eq_abs, sq_abs]
  have had : |A.det| ≤ ∏ j, Real.sqrt (∑ i, A i j ^ 2) := by
    have h1 := o.abs_volumeForm_apply_le v
    rw [o.volumeForm_robust' b v, hdet] at h1
    simpa [hnorm] using h1
  have hcol : ∀ j, Real.sqrt (∑ i, A i j ^ 2) ≤ η * μ := by
    intro j
    have hsum : ∑ i, A i j ^ 2 ≤ ((η : ℝ) * μ) ^ 2 := by
      have h1 : ∑ i, A i j ^ 2 ≤ ∑ _i : Fin η, μ ^ 2 := by
        apply Finset.sum_le_sum
        intro i _
        have := hA i j
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) this 2
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
      have h2 : (η : ℝ) ≤ (η : ℝ) ^ 2 := by
        rcases Nat.eq_zero_or_pos η with h | h
        · simp [h]
        · have : (1 : ℝ) ≤ η := by exact_mod_cast h
          nlinarith
      calc ∑ i, A i j ^ 2 ≤ η * μ ^ 2 := h1
        _ ≤ (η : ℝ) ^ 2 * μ ^ 2 := mul_le_mul_of_nonneg_right h2 (sq_nonneg μ)
        _ = ((η : ℝ) * μ) ^ 2 := by ring
    calc Real.sqrt (∑ i, A i j ^ 2) ≤ Real.sqrt (((η : ℝ) * μ) ^ 2) := Real.sqrt_le_sqrt hsum
      _ = η * μ := Real.sqrt_sq (by positivity)
  refine ⟨had, hcol, had.trans ?_⟩
  calc ∏ j, Real.sqrt (∑ i, A i j ^ 2) ≤ ∏ _j : Fin η, ((η : ℝ) * μ) :=
        Finset.prod_le_prod (fun j _ => Real.sqrt_nonneg _) (fun j _ => hcol j)
    _ = ((η : ℝ) * μ) ^ η := by simp
