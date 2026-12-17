-- Prove2me | solution 1 for GlobalTheory.CurvInterp.star_mulVec_dualGram
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T07:25:30.755479+00:00
-- url     : https://prove2.me/submissions/efcd85b4-0450-4878-b960-faaad1c7a6b5

import Mathlib
import Definitions.hex_78.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelGramPosSemidef
import Definitions.hex_eb.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneFormBoundConnectionTransfer
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det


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
variable {n : Type} [Fintype n] [DecidableEq n]
namespace GlobalTheory.CurvInterp
theorem _root_.solution {M : Matrix n n ℂ} (hM : IsUnit M.det) (u : n → ℂ) :
    star (Mᵀ *ᵥ (dualGram M *ᵥ star u)) = u := by
  rw [dualGram, mulVec_mulVec, ← transpose_mul, nonsing_inv_mul _ hM, transpose_one, one_mulVec,
    star_star]
end GlobalTheory.CurvInterp
