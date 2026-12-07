-- Prove2me | solution 1 for GlobalTheory.T.left_side_formula
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T22:59:50.265041+00:00
-- url     : https://prove2.me/submissions/aa4e2bf8-86b3-46a7-a3ff-e5e324e7903c

import Mathlib
import Definitions.hex_d0.hex_c5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeftSideFormula
import Definitions.hex_1a.hex_c3.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_BinaryMassMeans_MeanVal
import Definitions.hex_bd.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeftSideFormulaStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_04.hex_2e.Thm_GlobalTheory_CompanionTheory_SW_LS_lside
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory.Rg.Mass
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : Equi → CoCpt → LSide := by
  first | exact @GlobalTheory.CompanionTheory.SW.LS.lside | exact GlobalTheory.CompanionTheory.SW.LS.lside | (intros; apply GlobalTheory.CompanionTheory.SW.LS.lside <;> assumption)
end _root_.GlobalTheory.T
