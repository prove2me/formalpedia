-- Prove2me | solution 1 for LateralTheory.E.StepKPf.cpt_pre
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T19:59:13.910727+00:00
-- url     : https://prove2.me/submissions/97ab5122-ea15-46ac-a257-deffa4d64c8c

import Definitions.hex_62.hex_dd.Def_Development_EtaleCohomology_EtaleSheaves_ContStepPf
import Definitions.hex_aa.hex_f0.Def_Development_EtaleCohomology_EtaleSheaves_KummerInduction

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.E.t_E2Cut LateralTheory.E.ContPf LateralTheory.E.ContStepPf
open LateralTheory LateralTheory.E LateralTheory.E.StepKPf
variable {J : Type} [SmallCategory J]
namespace LateralTheory.E.StepKPf
theorem _root_.solution {Y X : Scheme.{0}} (e : Y ≅ X) (U : X.Opens) (hU : IsCompact (U : Set X)) :
    IsCompact ((e.hom ⁻¹ᵁ U : Y.Opens) : Set Y) :=
  (TopCat.homeoOfIso (Scheme.forgetToTop.mapIso e)).isCompact_preimage.mpr hU
end LateralTheory.E.StepKPf
