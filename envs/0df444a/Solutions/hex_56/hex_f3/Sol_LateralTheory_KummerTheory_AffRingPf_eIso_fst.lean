-- Prove2me | solution 1 for LateralTheory.KummerTheory.AffRingPf.eIso_fst
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T19:28:01.749872+00:00
-- url     : https://prove2.me/submissions/63b5024e-781b-4efd-9f14-31799e0fdb0a

import Definitions.hex_05.hex_4e.Def_Development_EtaleCohomology_KummerTheory_ContCut
import Definitions.hex_61.hex_1b.Def_Development_EtaleCohomology_KummerTheory_AffRingPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite
open LateralTheory LateralTheory.KummerTheory LateralTheory.KummerTheory.AffRingPf
variable {X : Scheme.{0}} [IsAffine X] {R : CommRingCat.{0}} (p : X ⟶ Spec R)
namespace LateralTheory.KummerTheory.AffRingPf
theorem _root_.solution (A : Under R) : (eIso p A).hom ≫ pullback.fst _ _ =
    Spec.map (pushout.inr A.hom (phi p)) ≫ X.isoSpec.inv :=
  (isPb p A).isoPullback_hom_fst
end LateralTheory.KummerTheory.AffRingPf
