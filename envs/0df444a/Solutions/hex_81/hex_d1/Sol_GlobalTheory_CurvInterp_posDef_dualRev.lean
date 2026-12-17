-- Prove2me | solution 1 for GlobalTheory.CurvInterp.posDef_dualRev
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T08:15:01.549576+00:00
-- url     : https://prove2.me/submissions/da32647a-7390-446d-b443-35f13ec9ddfb

import Mathlib
import Definitions.hex_78.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelGramPosSemidef
import Definitions.hex_eb.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneFormBoundConnectionTransfer
import Theorems.hex_ec.hex_27.Thm_GlobalTheory_CurvInterp_posDef_dualGram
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
namespace GlobalTheory.CurvInterp
theorem _root_.solution {M : Matrix (Fin q) (Fin q) ℂ} (hM : M.PosDef) : (dualRev M).PosDef :=
  (posDef_dualGram hM).submatrix Fin.rev_injective
end GlobalTheory.CurvInterp
