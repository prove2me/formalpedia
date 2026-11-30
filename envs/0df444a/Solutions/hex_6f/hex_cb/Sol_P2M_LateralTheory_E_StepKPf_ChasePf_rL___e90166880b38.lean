-- Prove2me | solution 1 for P2M_LateralTheory_E_StepKPf_ChasePf_rL___e90166880b38
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T20:02:29.24715+00:00
-- url     : https://prove2.me/submissions/1efcd2cc-9b8d-46b5-b341-000430f86bc9

import Definitions.hex_aa.hex_f0.Def_Development_EtaleCohomology_EtaleSheaves_KummerInduction
import Definitions.hex_01.hex_b7.Def_Development_EtaleCohomology_EtaleSheaves_KummerInduction_StepKOf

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
theorem _root_.solution {D : J ⥤ Scheme.{0}} (c : Cone D) {j0 : J} {X : Scheme.{0}} (e : D.obj j0 ≅ X) (U : X.Opens) {k : J}
    (f : k ⟶ j0) : rL c e U f ≫ (lv D e U f).ι = (lm c e U).ι ≫ c.π.app k :=
  Scheme.Hom.resLE_comp_ι _ _
end LateralTheory.E.StepKPf.ChasePf
