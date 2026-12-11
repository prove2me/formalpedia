-- Prove2me | solution 1 for GlobalTheory.BigOn.Exp.lowAt_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-11T17:45:05.597098+00:00
-- url     : https://prove2.me/submissions/8a4bf815-5966-4b5d-a94f-963fc6103243

import Mathlib
import Definitions.hex_c9.hex_11.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LevelOfOfSameBut
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_eb.hex_9b.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_NonemptyAlgHomOfIsRayOfDvd
import Definitions.hex_63.hex_70.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsEmptyOfNotAll
import Definitions.hex_7f.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowWeightStatement
import Theorems.hex_fc.hex_27.Thm_Formalism_BasicNotions_Host_q_dvd_discr
import Theorems.hex_22.hex_e9.Thm_Formalism_FrobeniusOrbits_Final_real
import Theorems.hex_0c.hex_12.Thm_GlobalTheory_EX_SpaceAt_real
import Theorems.hex_96.hex_4a.Thm_ReciprocityTheory_L2DbarEstimates_I_tw
import Theorems.hex_b7.hex_28.Thm_ReciprocityTheory_L2DbarEstimates_tw


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.BigTop GlobalTheory.BigOn GlobalTheory.BigOn.Exp
open GlobalTheory GlobalTheory.BigOn GlobalTheory.BigOn.Exp
namespace GlobalTheory.BigOn.Exp
theorem _root_.solution : LowAt := by
  refine ⟨1, one_pos, fun _ _ _ => ⟨⟨0, fun _ => 0, fun _ => 0, fun _ => 0⟩, fun Fm _ _ _ => ?_⟩⟩
  refine ⟨0, fun x hx _ i p hp _ w _ _ P hP => ?_⟩
  obtain ⟨Rc, -⟩ := hp.ties.real
  exact GlobalTheory.TwInputs.JoinModel.low_of_tied Rc.T.toTiedDataS.n.tw (GlobalTheory.TwInputs.JoinModel.q_dvd_discr _) _ P hP
end GlobalTheory.BigOn.Exp
