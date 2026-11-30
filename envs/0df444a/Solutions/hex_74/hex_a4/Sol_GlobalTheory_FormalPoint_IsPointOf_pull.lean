-- Prove2me | solution 1 for GlobalTheory.FormalPoint.IsPointOf.pull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T07:39:40.965626+00:00
-- url     : https://prove2.me/submissions/12a89d26-20bb-4112-a11f-df9fe11e6349

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_dd.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsRatioPoints
import Definitions.hex_55.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SplitTorusHomProperTrivialField
import Definitions.hex_96.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsUniqueFactorCompletedStalkOfMap
import Definitions.hex_91.hex_11.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueAlgEquivOfCompatibleQuotient
import Definitions.hex_b2.hex_23.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsPushoutQuotientMap
import Definitions.hex_d9.hex_01.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueIsPointOfDualNumber
import Theorems.hex_ce.hex_a2.Thm_GlobalTheory_FormalPoint_hasCoords_iff
import Theorems.hex_22.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_corr
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FormalPoint
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
variable {R : Type} [CommRing R] [IsDomain R] {I : Ideal R} {D : DegData R I}
  {A : PolAV (Spec (CommRingCat.of (FractionRing R)))}
  {G : Over (Spec (CommRingCat.of R))} [GrpObj G] [IsCommMonObj G] (U : UnifPre I D A G)
  {T : Over (Spec (CommRingCat.of R))}
variable {U}
namespace GlobalTheory.FormalPoint
namespace IsPointOf
theorem _root_.solution {T' : Over (Spec (CommRingCat.of R))} (k : T' ⟶ T) {g : GtPt D.toPre T}
    {g' : GtPt D.toPre T'} {x : T ⟶ G} (hx : IsPointOf U g x) (h : GtPt.IsPull k.left g g') :
    IsPointOf U g' (k ≫ x) := by
  intro e Z r y hy
  obtain ⟨h₁, h₂⟩ := (hasCoords_iff U e g _ _).1 (hx e Z (r ≫ k.left) y (hy.trans (Category.assoc _ _ _).symm))
  exact (hasCoords_iff U e g' _ _).2 ⟨by rw [h₁, h.1, Category.assoc], fun χ z J hJ =>
    (h₂ χ z J hJ).trans ((val_pull hJ _ _ _).symm.trans (val_corr hJ (h.2 χ) r).symm)⟩
end IsPointOf
end GlobalTheory.FormalPoint
