-- Prove2me | solution 1 for GlobalTheory.T.exponent_to_saturation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-19T09:58:31.174596+00:00
-- url     : https://prove2.me/submissions/b9c424a6-87f4-4e3a-a9c0-327745d8f16a

import Mathlib
import Definitions.hex_78.hex_f8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExponentToSaturation
import Mathlib
import Definitions.hex_63.hex_ca.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameReading_ExpToSat
import Definitions.hex_ac.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExponentToSaturationStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_ba.hex_cf.Thm_GlobalTheory_CompanionTheory_ExpProd_expToSat
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.Tail PositivityTheory.Rg.BcB.F.Tail.PExp
set_option maxHeartbeats 1000000
namespace PositivityTheory.Rg.BcB.F.Tail.PExp
namespace _root_.GlobalTheory.T
theorem _root_.solution : PositivityTheory.Rg.BcB.F.Tail.PExp.ExpToSat := by
  first | exact @GlobalTheory.CompanionTheory.ExpProd.expToSat | exact GlobalTheory.CompanionTheory.ExpProd.expToSat | (intros; apply GlobalTheory.CompanionTheory.ExpProd.expToSat <;> assumption)
end _root_.GlobalTheory.T
end PositivityTheory.Rg.BcB.F.Tail.PExp
