-- Prove2me | solution 1 for GlobalTheory.PullIso.pull_chart_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T09:41:34.506196+00:00
-- url     : https://prove2.me/submissions/72a7a74f-5152-429d-be65-55310d798f2a

import Mathlib
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_1d.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_SemicharacterSqEqOneOfSymmetric
import Definitions.hex_a9.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_SurjectiveOfComplexPointsLiftOfUniversallyClosed
import Definitions.hex_db.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_IsReducedSchemeOfSmoothOfIsIntegrallyClosed
import Definitions.hex_20.hex_11.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_AppLESurjective
import Definitions.hex_26.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LbIsoPowOfHermFormPullEq
import Theorems.hex_fd.hex_9c.Thm_GlobalTheory_CubeValues_le_preimage_wchart
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj MeasureTheory NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
noncomputable section
open GlobalTheory
open GlobalTheory.PullIso
open CubeValues SymmetricSemicharacter ComplexPoints
variable {X : Scheme.{0}}
namespace GlobalTheory.PullIso
theorem _root_.solution {Y : Scheme.{0}} (x : Sp ℂ ⟶ X) (L : LB Y) (f : X ⟶ Y) (J : PUnit → L.ι) :
    ⊤ ≤ x ⁻¹ᵁ (L.pull f).U J ↔ ⊤ ≤ (x ≫ f) ⁻¹ᵁ L.U (J PUnit.unit) :=
  (le_preimage_wchart x L (K := PUnit) (fun _ => f) J).trans
    ⟨fun h => h PUnit.unit, fun h _ => h⟩
end GlobalTheory.PullIso
