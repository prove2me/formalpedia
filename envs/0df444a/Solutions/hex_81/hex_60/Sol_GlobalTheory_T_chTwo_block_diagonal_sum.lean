-- Prove2me | solution 1 for GlobalTheory.T.chTwo_block_diagonal_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T02:20:37.418185+00:00
-- url     : https://prove2.me/submissions/acaee7dd-b5d9-49b2-be7d-0b160f5b4dd4

import Mathlib
import Definitions.hex_be.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChTwoBlockDiagonalSum
import Mathlib
import Definitions.hex_80.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExtFormAdjEqNegSecondForm
import Definitions.hex_4a.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChTwoBlockDiagonalSumStatement
import Theorems.hex_fe.hex_8a.Thm_P2M_GlobalTheory_ChTwoBlockDiag_chTwo_blockDiagonal__1a15e4ae4bc4


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology GlobalTheory.HermFrame
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] {ι : Type} [Fintype ι] [DecidableEq ι] {μ : ι → ℕ} {H : ∀ τ, E → Matrix (Fin (μ τ)) (Fin (μ τ)) ℂ} {z : E}, (∀ τ, MContDiffAt 2 (H τ) z) → (∀ τ, IsUnit (H τ z).det) → ∀ ξ₁ η₁ ξ₂ η₂ : E, chTwo (fun x => Matrix.blockDiagonal' fun τ => H τ x) z ξ₁ η₁ ξ₂ η₂ = ∑ τ, chTwo (H τ) z ξ₁ η₁ ξ₂ η₂ := by
  first | exact @GlobalTheory.ChTwoBlockDiag.chTwo_blockDiagonal' | exact GlobalTheory.ChTwoBlockDiag.chTwo_blockDiagonal' | (intros; apply GlobalTheory.ChTwoBlockDiag.chTwo_blockDiagonal' <;> assumption)
end _root_.GlobalTheory.T
