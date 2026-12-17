-- Prove2me | solution 1 for GlobalTheory.CurvInterp.conn_dualRev
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T08:18:29.542292+00:00
-- url     : https://prove2.me/submissions/2475f70a-ccb3-4f68-93c8-ae0e46e20fd8

import Mathlib
import Definitions.hex_78.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelGramPosSemidef
import Definitions.hex_eb.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneFormBoundConnectionTransfer
import Theorems.hex_2d.hex_60.Thm_GlobalTheory_HermFrame_conn_dual
import Theorems.hex_92.hex_f6.Thm_GlobalTheory_HermFrame_conn_submatrix_equiv
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_cc.hex_19.Thm_GlobalTheory_LocalQuad_HermClass_Congr_submatrix


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.HermFrame
open scoped ComplexOrder
open GlobalTheory GlobalTheory.CurvInterp
variable {q : ℕ}
variable {e : ℕ} {U : Set (Fin e → ℂ)} {H : (Fin e → ℂ) → Matrix (Fin q) (Fin q) ℂ}
namespace GlobalTheory.CurvInterp
theorem _root_.solution {z : Fin e → ℂ} (h : MContDiffAt 1 H z) (hu : IsUnit (H z).det)
    (ξ : Fin e → ℂ) :
    conn (fun x => dualRev (H x)) z ξ = (-(conn H z ξ)ᵀ).submatrix Fin.rev Fin.rev := by
  have := conn_submatrix_equiv (fun x => dualGram (H x)) Fin.revPerm z ξ
  rw [conn_dual h hu] at this
  exact this
end GlobalTheory.CurvInterp
