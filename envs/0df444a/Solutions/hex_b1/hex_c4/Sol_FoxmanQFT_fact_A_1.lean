-- Prove2me | solution 1 for FoxmanQFT.fact_A_1
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-08T07:31:16.70775+00:00
-- url     : https://prove2.me/submissions/70c7180b-69f4-48a2-816d-3e1b25044fd2

import Definitions.hex_f3.hex_f6.Def_SemisimpleQFT_Fourier

open scoped Matrix.Norms.L2Operator

theorem solution {ι : Type*} [Fintype ι] [DecidableEq ι] (G : Matrix ι ι ℂ) (ε : ℝ)
    (hG : QAlgorithms.specNorm (G - 1) ≤ ε) (hε : ε < 1) :
    IsUnit G ∧ QAlgorithms.specNorm (G⁻¹ - 1) ≤ ε / (1 - ε) := by
  set X : Matrix ι ι ℂ := 1 - G with hX
  have hXn : ‖X‖ ≤ ε := by
    have h : QAlgorithms.specNorm (G - 1) = ‖G - 1‖ := rfl
    rw [hX, norm_sub_rev]
    exact h ▸ hG
  have hX1 : ‖X‖ < 1 := lt_of_le_of_lt hXn hε
  -- Neumann series: `G = 1 - X` is a unit with inverse `∑ Xⁿ`
  let u := Units.oneSub X hX1
  have hu : (u : Matrix ι ι ℂ) = G := by
    simp only [u, Units.val_oneSub, hX, sub_sub_cancel]
  have hunit : IsUnit G := hu ▸ u.isUnit
  refine ⟨hunit, ?_⟩
  have hinv : G⁻¹ = ∑' n : ℕ, X ^ n := by
    rw [Matrix.nonsing_inv_eq_ringInverse, ← hu, Ring.inverse_unit]
    rfl
  have hGi : ‖G⁻¹‖ ≤ (1 - ε)⁻¹ := by
    have hone : ‖(1 : Matrix ι ι ℂ)‖ ≤ 1 := by
      rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
      exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ => by simp
    rw [hinv]
    refine (tsum_geometric_le_of_norm_lt_one X hX1).trans ?_
    have : (1 - ‖X‖)⁻¹ ≤ (1 - ε)⁻¹ := inv_anti₀ (by linarith) (by linarith)
    linarith
  have hdiff : G⁻¹ - 1 = G⁻¹ * X := by
    rw [hX, mul_sub, mul_one,
      Matrix.nonsing_inv_mul G ((Matrix.isUnit_iff_isUnit_det G).mp hunit)]
  show ‖G⁻¹ - 1‖ ≤ ε / (1 - ε)
  rw [hdiff]
  calc ‖G⁻¹ * X‖ ≤ ‖G⁻¹‖ * ‖X‖ := norm_mul_le _ _
    _ ≤ (1 - ε)⁻¹ * ε := mul_le_mul hGi hXn (norm_nonneg _) (inv_nonneg.mpr (by linarith))
    _ = ε / (1 - ε) := by rw [div_eq_inv_mul]
