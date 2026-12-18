-- Prove2me | solution 1 for GlobalTheory.T.macdonald_inverse_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T23:28:26.376825+00:00
-- url     : https://prove2.me/submissions/5609f6eb-7643-48cc-a02d-07087ca182ed

import Mathlib
import Definitions.hex_98.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MacdonaldInverseOf
import Definitions.hex_9b.hex_ef.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_LeviMatchingWords_SplitPlaceGeneratorPowers
import Definitions.hex_78.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MacdonaldInverseOfStatement
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_d1.hex_fe.Thm_GlobalTheory_CompanionTheory_MacInvPf_macInvOf
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : PositivityTheory.Rg.BcB.F.MLM.MacInvOf := by
  first | exact @GlobalTheory.CompanionTheory.MacInvPf.macInvOf | exact GlobalTheory.CompanionTheory.MacInvPf.macInvOf | (intros; apply GlobalTheory.CompanionTheory.MacInvPf.macInvOf <;> assumption)
end _root_.GlobalTheory.T
