-- Prove2me | solution 1 for UpperTheory.Top.zero_free_all_of_green_v_win
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-18T03:20:44.761103+00:00
-- url     : https://prove2.me/submissions/0cf013ef-bbf5-4499-8d46-5d95072d0453

import Definitions.hex_b7.hex_2e.Def_Development_AutomorphicArithmetic_CharacterBoxes_EveryCharacter
import Definitions.hex_68.hex_78.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_CohomologicalCsdTempered
import Definitions.hex_56.hex_fd.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_Hyps
import Definitions.hex_b9.hex_df.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_DefiniteSideCondition
import Definitions.hex_d1.hex_bc.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_ShapeOf
import Definitions.hex_07.hex_98.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_TopShape
import Definitions.hex_0b.hex_9f.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_TopPlug
import Theorems.hex_a5.hex_e7.Thm_Formalism_L2_GlobalTheoryTheory_FamCol_ColFacts_elim
import Theorems.hex_aa.hex_3a.Thm_GlobalTheory_Fc_Row_elim
import Theorems.hex_1c.hex_8b.Thm_GlobalTheory_Fc_forall_goal_of_shape_of_hyps
import Theorems.hex_b9.hex_7a.Thm_UpperTheory_Top_shape_closed_link_n_of_green
import Theorems.hex_e8.hex_2d.Thm_UpperTheory_Top_supplyChi
import Theorems.hex_80.hex_87.Thm_UpperTheory_Top_zeroFreeAll_of_topG


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
open Formalism.BasicNotions Formalism.MainNotions GlobalTheory.Fc
namespace UpperTheory.Top
theorem _root_.solution (hG : GlobalTheory.GLq.Green) (hV : UpperTheory.Top.VWin)
    (h : Nonempty (_root_.GlobalTheory.Fc.HypsAlt (fun 𝒞 => Closed 𝒞 fun Fm _ => LinkN Fm) _root_.GlobalTheory.Fc.DefiniteSideCondition)) : Formalism.HC.ZeroFreeAll :=
  h.elim fun h => UpperTheory.Top.zeroFreeAll_of_topG (la := 3 / 2) (by norm_num)
    (_root_.GlobalTheory.Fc.forall_goal_of_shape_of_hyps _ _ _ _ (_root_.UpperTheory.Top.shape_closed_link_n_of_green hG) trivial trivial h) fun ψ => UpperTheory.Top.supplyChi ψ (hV ψ)
end UpperTheory.Top
