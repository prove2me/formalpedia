-- Prove2me | solution 1 for P2M_LateralTheory_E_StepKPf_ChasePf_rD___62590739c502
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T20:02:09.656132+00:00
-- url     : https://prove2.me/submissions/09bf0dbc-1bd3-4dc1-ba4e-474ebfa72f76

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
theorem _root_.solution (D : J ⥤ Scheme.{0}) {j0 : J} {X : Scheme.{0}} (e : D.obj j0 ≅ X) (U : X.Opens) {k l : J}
    (f : k ⟶ j0) (g : l ⟶ k) : rD D e U f g ≫ (lv D e U f).ι = (lv D e U (g ≫ f)).ι ≫ D.map g :=
  Scheme.Hom.resLE_comp_ι _ _
end LateralTheory.E.StepKPf.ChasePf
