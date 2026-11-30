-- Prove2me | solution 1 for GlobalTheory.exists_isUnit_mul_transpose_eq_of_posDef
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T02:26:07.198053+00:00
-- url     : https://prove2.me/submissions/ce87983e-c9df-4bf7-ab1d-36d47d150353

import Mathlib
import Definitions.hex_60.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PosDefEqMulTranspose

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open GlobalTheory
open scoped MatrixOrder
namespace GlobalTheory
theorem _root_.solution :
    ∀ (g : ℕ) (Y : Matrix (Fin g) (Fin g) ℝ), Y.PosDef →
      ∃ A : Matrix (Fin g) (Fin g) ℝ, IsUnit A ∧ A * Aᵀ = Y := by
  intro g Y hY
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hY.posSemidef.nonneg
  have hB' : Bᵀ * Bᵀᵀ = Y := by
    rw [hB, Matrix.transpose_transpose, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  refine ⟨Bᵀ, ?_, hB'⟩
  have hd : (Bᵀ * Bᵀᵀ).det ≠ 0 := by rw [hB']; exact hY.det_pos.ne'
  rw [Matrix.det_mul] at hd
  exact (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul hd))
end GlobalTheory
