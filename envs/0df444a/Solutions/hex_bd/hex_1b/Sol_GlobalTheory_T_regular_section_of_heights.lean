-- Prove2me | solution 1 for GlobalTheory.T.regular_section_of_heights
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T08:50:20.560155+00:00
-- url     : https://prove2.me/submissions/030ea419-8775-483f-964c-cbb75c40b429

import Mathlib
import Definitions.hex_92.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RegularSectionOfHeights
import Definitions.hex_a6.hex_84.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_ThetaIdempotents_HeckeEta
import Definitions.hex_0c.hex_3d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RegularSectionOfHeightsStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_e4.hex_2e.Thm_GlobalTheory_CompanionTheory_RSecPf_rSec_of_htExist
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory.Rg.Rsw
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : HtExist → RSec := by
  first | exact @GlobalTheory.CompanionTheory.RSecPf.rSec_of_htExist | exact GlobalTheory.CompanionTheory.RSecPf.rSec_of_htExist | (intros; apply GlobalTheory.CompanionTheory.RSecPf.rSec_of_htExist <;> assumption)
end _root_.GlobalTheory.T
