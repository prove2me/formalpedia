-- Prove2me | solution 1 for GlobalTheory.CurveBaseChange.locMap_algebraMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-05T18:48:32.116513+00:00
-- url     : https://prove2.me/submissions/f9b4e928-710d-4778-bec0-4bfe9738ee8c

import Definitions.hex_dd.hex_9c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TateUnramifiedOfTorsionUnramified_0b5d84df6035189c
import Definitions.hex_af.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_OfDerivationFnOn
import Definitions.hex_3b.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CurveBaseChangeTwoDistinctPointsOfField
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj Pointwise
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.HTLat GlobalTheory.Published GlobalTheory.Published.AbVarRed IsLocalRing
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.CurveBaseChange
variable {R F : Type} [CommRing R] [Field F] (ψ : R →+* F) (P₁ : Polynomial R)
namespace GlobalTheory.CurveBaseChange
theorem _root_.solution (p : Polynomial R) :
    locMap ψ P₁ (algebraMap (Polynomial R) _ p) = algebraMap (Polynomial F) _ (p.map ψ) := by
  unfold locMap IsLocalization.Away.map
  erw [IsLocalization.map_eq]
  rfl
end GlobalTheory.CurveBaseChange
