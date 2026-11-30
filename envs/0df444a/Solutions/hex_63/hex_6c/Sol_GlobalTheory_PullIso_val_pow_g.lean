-- Prove2me | solution 1 for GlobalTheory.PullIso.val_pow_g
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T09:08:35.305242+00:00
-- url     : https://prove2.me/submissions/878fd68e-1a32-4fe9-8d9c-9768b76025e4

import Mathlib
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_1d.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_SemicharacterSqEqOneOfSymmetric
import Definitions.hex_a9.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_SurjectiveOfComplexPointsLiftOfUniversallyClosed
import Definitions.hex_db.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_IsReducedSchemeOfSmoothOfIsIntegrallyClosed
import Definitions.hex_20.hex_11.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_AppLESurjective
import Definitions.hex_26.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LbIsoPowOfHermFormPullEq
import Theorems.hex_26.hex_b3.Thm_GlobalTheory_CubeValues_val_linComb
import Theorems.hex_09.hex_49.Thm_GlobalTheory_SymmetricSemicharacter_valueRules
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
theorem _root_.solution (x : Sp ℂ ⟶ X) (L : LB X) (n : ℕ) (J J' : PUnit → L.ι)
    (h : ⊤ ≤ x ⁻¹ᵁ (lbPow L n).U J) (h' : ⊤ ≤ x ⁻¹ᵁ (lbPow L n).U J') :
    valAt' x ((lbPow L n).U J ⊓ (lbPow L n).U J') ((lbPow L n).g J J').val =
      valAt' x (L.U (J PUnit.unit) ⊓ L.U (J' PUnit.unit)) (L.g _ _).val ^ n := by
  refine (val_linComb x valueRules L (K := PUnit) (fun _ => 𝟙 X) _ J J' h h').trans ?_
  rw [Fintype.prod_unique, Category.comp_id, zpow_natCast]
end GlobalTheory.PullIso
