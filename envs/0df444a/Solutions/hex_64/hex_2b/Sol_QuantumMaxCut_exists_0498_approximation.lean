-- Prove2me | solution 1 for QuantumMaxCut.exists_0498_approximation
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-12T02:09:24.822591+00:00
-- url     : https://prove2.me/submissions/c10d8441-0fee-4ba2-a334-93a0fe0c2645

import Theorems.hex_ff.hex_bc.Thm_QuantumMaxCut_exists_half_approximation

open QuantumMaxCut

theorem solution :
    ∃ A : QuantumMaxCut.Algorithm,
      QuantumMaxCut.PolynomialTime A ∧
      QuantumMaxCut.ApproximationRatio A (0.498 : ℝ) := by
  obtain ⟨A, hpoly, hhalf⟩ := QuantumMaxCut.exists_half_approximation
  refine ⟨A, hpoly, fun G => ?_⟩
  obtain ⟨hw, hE⟩ := hhalf G
  refine ⟨hw, fun ψ hψ => le_trans ?_ (hE ψ hψ)⟩
  apply mul_le_mul_of_nonneg_right (by norm_num : (0.498 : ℝ) ≤ 0.5)
  unfold energy
  refine Finset.sum_nonneg fun e _ => mul_nonneg (by positivity) ?_
  exact Finset.sum_nonneg fun x _ => Complex.normSq_nonneg _
