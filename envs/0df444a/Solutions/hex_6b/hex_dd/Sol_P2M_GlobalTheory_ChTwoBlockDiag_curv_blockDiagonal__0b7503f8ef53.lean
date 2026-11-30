-- Prove2me | solution 1 for P2M_GlobalTheory_ChTwoBlockDiag_curv_blockDiagonal__0b7503f8ef53
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T18:54:06.437126+00:00
-- url     : https://prove2.me/submissions/176a8172-4861-496b-9a18-0595e4dcf37e

import Mathlib
import Definitions.hex_80.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExtFormAdjEqNegSecondForm
import Definitions.hex_be.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChTwoBlockDiagonalSum
import Theorems.hex_11.hex_4f.Thm_P2M_GlobalTheory_ChTwoBlockDiag_mdbar_blockDiagonal__4240ea35b800
import Theorems.hex_68.hex_60.Thm_P2M_GlobalTheory_ChTwoBlockDiag_conn_blockDiagonal__7f50caa3ef19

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
theorem _root_.solution {H : ∀ τ, E → Matrix (Fin (μ τ)) (Fin (μ τ)) ℂ} {z : E}
    (h : ∀ τ, MContDiffAt 2 (H τ) z) (hu : ∀ τ, IsUnit (H τ z).det) (ξ η : E) :
    curv (fun x => blockDiagonal' fun τ => H τ x) z ξ η =
      blockDiagonal' fun τ => curv (H τ) z ξ η := by
  have he : (fun x => conn (fun x => blockDiagonal' fun τ => H τ x) x ξ) =ᶠ[𝓝 z]
      fun x => blockDiagonal' fun τ => conn (H τ) x ξ := by
    filter_upwards [eventually_all.2 fun τ => (h τ).eventually_isUnit (hu τ)] with x hx
    exact conn_blockDiagonal' H hx ξ
  rw [curv, mdbar_congr he, mdbar_blockDiagonal' (fun τ x => conn (H τ) x ξ),
    ← blockDiagonal'_neg]
  rfl
end GlobalTheory.ChTwoBlockDiag
