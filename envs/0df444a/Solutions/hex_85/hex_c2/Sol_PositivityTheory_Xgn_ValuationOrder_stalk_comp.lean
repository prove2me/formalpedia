-- Prove2me | solution 1 for PositivityTheory.Xgn.ValuationOrder.stalk_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T17:09:01.146562+00:00
-- url     : https://prove2.me/submissions/e0f67c61-fd66-48e6-bcb3-78d18921acd4

import Mathlib
import Definitions.hex_fd.hex_53.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LevelSectionsExactKernelLocusOpen
import Definitions.hex_46.hex_28.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_ValuationAtCentreOrder

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.ValuationOrder
namespace PositivityTheory.Xgn.ValuationOrder
theorem _root_.solution {X : Scheme.{0}} {R S : CommRingCat.{0}} [IsLocalRing R] [IsLocalRing S]
    (z : Spec R ⟶ X) (φ : R ⟶ S) :
    X.presheaf.stalkSpecializes (specializes_comp z φ) ≫ Scheme.stalkClosedPointTo (Spec.map φ ≫ z) =
      Scheme.stalkClosedPointTo z ≫ φ := by
  apply Spec.map_injective
  rw [← cancel_mono (X.fromSpecStalk (z (IsLocalRing.closedPoint R))), Spec.map_comp, Spec.map_comp,
    Category.assoc, Category.assoc, Scheme.SpecMap_stalkSpecializes_fromSpecStalk,
    Scheme.Spec_stalkClosedPointTo_fromSpecStalk, Scheme.Spec_stalkClosedPointTo_fromSpecStalk]
end PositivityTheory.Xgn.ValuationOrder
