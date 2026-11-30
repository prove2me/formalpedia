-- Prove2me | solution 1 for P2M_GlobalTheory_ChTwoBlockDiag_conn_blockDiagonal__7f50caa3ef19
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T17:34:31.11602+00:00
-- url     : https://prove2.me/submissions/5c101893-a465-4b78-bb20-af5f99841c13

import Mathlib
import Definitions.hex_80.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExtFormAdjEqNegSecondForm
import Definitions.hex_be.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChTwoBlockDiagonalSum
import Theorems.hex_8c.hex_78.Thm_P2M_GlobalTheory_ChTwoBlockDiag_mdel_blockDiagonal__cd2a57b48dd8
import Theorems.hex_ba.hex_27.Thm_P2M_GlobalTheory_ChTwoBlockDiag_inv_blockDiagonal__of_isUnit_1812ae1ad7c0
import Theorems.hex_3c.hex_26.Thm_GlobalTheory_HermFrame_opNorm_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.HermFrame.opNorm_zero



set_option autoImplicit false
open Matrix Filter Topology GlobalTheory.HermFrame
open GlobalTheory GlobalTheory.ChTwoBlockDiag
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E] {ι : Type} [DecidableEq ι] {μ : ι → ℕ}
variable [Fintype ι]
namespace GlobalTheory.ChTwoBlockDiag
theorem _root_.solution (H : ∀ τ, E → Matrix (Fin (μ τ)) (Fin (μ τ)) ℂ) {z : E}
    (hu : ∀ τ, IsUnit (H τ z).det) (ξ : E) :
    conn (fun x => blockDiagonal' fun τ => H τ x) z ξ =
      blockDiagonal' fun τ => conn (H τ) z ξ := by
  simp only [conn]
  rw [mdel_blockDiagonal', blockDiagonal'_transpose, blockDiagonal'_transpose,
    inv_blockDiagonal'_of_isUnit _ fun τ => by rw [det_transpose]; exact hu τ,
    ← blockDiagonal'_mul]
end GlobalTheory.ChTwoBlockDiag
