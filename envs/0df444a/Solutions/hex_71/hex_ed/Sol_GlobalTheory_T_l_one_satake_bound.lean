-- Prove2me | solution 1 for GlobalTheory.T.l_one_satake_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-19T09:54:14.879716+00:00
-- url     : https://prove2.me/submissions/ce1383e4-ebdd-44e9-9bd0-0193c7da584d

import Mathlib
import Definitions.hex_8f.hex_30.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LOneSatakeBound
import Definitions.hex_6b.hex_90.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_StrictDominance_SatakeSocle_SocleOne
import Definitions.hex_97.hex_d1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LOneSatakeBoundStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_f9.hex_a5.Thm_GlobalTheory_CompanionTheory_OneSat_lOneSat
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.SplitWeil ValuativeRel
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : PositivityTheory.SphericalProduct.LOneSat := by
  first | exact @GlobalTheory.CompanionTheory.OneSat.lOneSat | exact GlobalTheory.CompanionTheory.OneSat.lOneSat | (intros; apply GlobalTheory.CompanionTheory.OneSat.lOneSat <;> assumption)
end _root_.GlobalTheory.T
