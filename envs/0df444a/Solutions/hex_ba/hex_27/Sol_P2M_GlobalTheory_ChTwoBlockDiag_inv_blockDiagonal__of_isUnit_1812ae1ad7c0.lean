-- Prove2me | solution 1 for P2M_GlobalTheory_ChTwoBlockDiag_inv_blockDiagonal__of_isUnit_1812ae1ad7c0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T17:08:03.693049+00:00
-- url     : https://prove2.me/submissions/309d64be-c310-40d0-b0c9-02cbcd1860c0

import Mathlib
import Definitions.hex_80.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExtFormAdjEqNegSecondForm
import Definitions.hex_be.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChTwoBlockDiagonalSum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology GlobalTheory.HermFrame
open GlobalTheory GlobalTheory.ChTwoBlockDiag
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E] {ι : Type} [DecidableEq ι] {μ : ι → ℕ}
variable [Fintype ι]
namespace GlobalTheory.ChTwoBlockDiag
theorem _root_.solution (M : ∀ τ, Matrix (Fin (μ τ)) (Fin (μ τ)) ℂ)
    (hu : ∀ τ, IsUnit (M τ).det) :
    (blockDiagonal' M)⁻¹ = blockDiagonal' fun τ => (M τ)⁻¹ := by
  refine Matrix.inv_eq_right_inv ?_
  rw [← blockDiagonal'_mul, ← blockDiagonal'_one]
  congr 1
  funext τ
  exact mul_nonsing_inv _ (hu τ)
end GlobalTheory.ChTwoBlockDiag
