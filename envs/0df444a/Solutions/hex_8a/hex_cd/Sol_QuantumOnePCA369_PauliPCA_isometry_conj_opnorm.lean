-- Prove2me | solution 1 for QuantumOnePCA369.PauliPCA.isometry_conj_opnorm
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T18:43:07.236467+00:00
-- url     : https://prove2.me/submissions/f72d81c7-e4ae-4916-a2f0-6fae4936e838

import Mathlib
open Matrix
open scoped Matrix.Norms.L2Operator
namespace QuantumOnePCA369.PauliPCA.ICaux
theorem iso {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Nonempty κ]
    (U : Matrix ι κ ℂ) (ξ : Matrix κ κ ℂ) (hU : Uᴴ * U = 1) :
    ‖U‖ = 1 ∧ ‖U * ξ * Uᴴ‖ = ‖ξ‖ := by
  have hn : ‖U‖ = 1 := by
    have h := l2_opNorm_conjTranspose_mul_self U
    rw [hU] at h
    have h1 : ‖(1 : Matrix κ κ ℂ)‖ = 1 := norm_one
    rw [h1] at h
    have h0 : 0 ≤ ‖U‖ := norm_nonneg _
    nlinarith [sq_nonneg (‖U‖ - 1), sq_nonneg (‖U‖ + 1)]
  have hnt : ‖Uᴴ‖ = 1 := by rw [l2_opNorm_conjTranspose, hn]
  refine ⟨hn, le_antisymm ?_ ?_⟩
  · calc ‖U * ξ * Uᴴ‖ ≤ ‖U * ξ‖ * ‖Uᴴ‖ := l2_opNorm_mul _ _
      _ ≤ (‖U‖ * ‖ξ‖) * ‖Uᴴ‖ := by gcongr; exact l2_opNorm_mul _ _
      _ = ‖ξ‖ := by rw [hn, hnt]; ring
  · have hξ : ξ = Uᴴ * (U * ξ * Uᴴ) * U := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hU, Matrix.one_mul, Matrix.mul_assoc, hU,
        Matrix.mul_one]
    calc ‖ξ‖ = ‖Uᴴ * (U * ξ * Uᴴ) * U‖ := by rw [← hξ]
      _ ≤ ‖Uᴴ * (U * ξ * Uᴴ)‖ * ‖U‖ := l2_opNorm_mul _ _
      _ ≤ (‖Uᴴ‖ * ‖U * ξ * Uᴴ‖) * ‖U‖ := by gcongr; exact l2_opNorm_mul _ _
      _ = ‖U * ξ * Uᴴ‖ := by rw [hn, hnt]; ring
end QuantumOnePCA369.PauliPCA.ICaux
open Matrix in
open scoped Matrix.Norms.L2Operator in
theorem solution :
    ∀ {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Nonempty κ] (U : Matrix ι κ ℂ) (ξ : Matrix κ κ ℂ), Uᴴ * U = 1 → ‖U‖ = 1 ∧ ‖U * ξ * Uᴴ‖ = ‖ξ‖ := by
  intro ι κ _ _ _ _ _ U ξ hU
  exact QuantumOnePCA369.PauliPCA.ICaux.iso U ξ hU
