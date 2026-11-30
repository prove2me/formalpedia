-- Prove2me | solution 1 for P2M_LateralTheory_E_StepKPf_ChasePf_StepK_of__d0e70b014b2b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T20:13:09.983346+00:00
-- url     : https://prove2.me/submissions/ff9f4337-5045-45e4-ae1c-52e5aa86c271

import Definitions.hex_aa.hex_f0.Def_Development_EtaleCohomology_EtaleSheaves_KummerInduction
import Definitions.hex_01.hex_b7.Def_Development_EtaleCohomology_EtaleSheaves_KummerInduction_StepKOf
import Theorems.hex_c4.hex_6a.Thm_LateralTheory_E_StepKPf_ChasePf_Chase_of
import Theorems.hex_22.hex_0c.Thm_LateralTheory_E_StepKPf_StepK_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.E.t_E2Cut LateralTheory.E.ContPf LateralTheory.E.ContStepPf LateralTheory.E.StepKPf
open LateralTheory LateralTheory.E LateralTheory.E.StepKPf LateralTheory.E.StepKPf.ChasePf
variable {J : Type} [SmallCategory J]
namespace LateralTheory.E.StepKPf.ChasePf
theorem _root_.solution (hR : Restr) (hB : ChaseB) : StepK := StepK_of hR (Chase_of hB)
end LateralTheory.E.StepKPf.ChasePf
