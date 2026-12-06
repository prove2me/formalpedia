-- Prove2me | solution 2 for GlobalTheory.T.pair_multiplicity_generic_unitary
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T01:05:06.672109+00:00
-- url     : https://prove2.me/submissions/949ee2c1-e293-4b8f-93b9-9e3e43145d2a

import Mathlib
import Definitions.hex_65.hex_11.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PairMultiplicityGenericUnitary
import Mathlib
import Definitions.hex_35.hex_11.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InjectiveWedgeHighestCoefficient
import Definitions.hex_ec.hex_d3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PairMultiplicityGenericUnitaryStatement
import Theorems.hex_94.hex_12.Thm_GlobalTheory_CompanionTheory_PairMult_COU_genCOU2
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.PairMult
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.CompanionTheory.PairMult.GenCOU2 := by
  first | exact @GlobalTheory.CompanionTheory.PairMult.COU.genCOU2 | exact GlobalTheory.CompanionTheory.PairMult.COU.genCOU2 | (intros; apply GlobalTheory.CompanionTheory.PairMult.COU.genCOU2 <;> assumption)
end _root_.GlobalTheory.T
