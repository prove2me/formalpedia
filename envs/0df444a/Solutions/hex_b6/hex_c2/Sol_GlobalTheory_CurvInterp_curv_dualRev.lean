-- Prove2me | solution 1 for GlobalTheory.CurvInterp.curv_dualRev
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T07:49:54.694151+00:00
-- url     : https://prove2.me/submissions/aff69b15-1255-4137-bc10-144dd61cbe32

import Mathlib
import Definitions.hex_78.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelGramPosSemidef
import Definitions.hex_eb.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneFormBoundConnectionTransfer
import Theorems.hex_44.hex_af.Thm_GlobalTheory_HermFrame_curv_dual
import Theorems.hex_a6.hex_fe.Thm_GlobalTheory_HermFrame_curv_submatrix_equiv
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
theorem _root_.solution {z : Fin e → ℂ} (h : MContDiffAt 2 H z) (hu : IsUnit (H z).det)
    (ξ η : Fin e → ℂ) :
    curv (fun x => dualRev (H x)) z ξ η = (-(curv H z ξ η)ᵀ).submatrix Fin.rev Fin.rev := by
  have := curv_submatrix_equiv (fun x => dualGram (H x)) Fin.revPerm z ξ η
  rw [curv_dual h hu] at this
  exact this
end GlobalTheory.CurvInterp
