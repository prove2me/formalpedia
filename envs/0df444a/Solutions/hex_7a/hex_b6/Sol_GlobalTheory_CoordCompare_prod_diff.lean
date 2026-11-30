-- Prove2me | solution 1 for GlobalTheory.CoordCompare.prod_diff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T07:14:50.846044+00:00
-- url     : https://prove2.me/submissions/8ed92943-f18c-4d64-a8b1-3afcf0e7193e

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_ff.hex_a9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBLocalC
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_e6.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RosVal
import Definitions.hex_dd.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsRatioPoints
import Definitions.hex_05.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_InvariantFunctionsDescend
import Definitions.hex_60.hex_17.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SecEqZeroAndHomEqOfThickenings
import Definitions.hex_71.hex_22.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsIsGenOfInvariant
import Definitions.hex_13.hex_03.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UnifPreCAndCoordCorrespond

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.CoordCompare
namespace GlobalTheory.CoordCompare
theorem _root_.solution {S : Scheme.{0}} {A Y Z : Over S} [GrpObj A] (y : Y ⟶ A) (a b : 𝟙_ (Over S) ⟶ A)
    (r : Z ⟶ Y) {U : Type} [CommGroup U] (h : (Z.left ⟶ A.left) → U) :
    ∏ k, h (r.left ≫ diffφ y a b k) ^ (![1, -1, 1, -1] : Fin 4 → ℤ) k =
      h ((r ≫ y) * (toUnit Z ≫ b)).left * (h ((r ≫ y) * (toUnit Z ≫ a)).left)⁻¹ *
        h (toUnit Z ≫ a).left * (h (toUnit Z ≫ b).left)⁻¹ := by
  rw [Fin.prod_univ_four]
  show h (r ≫ (y * (toUnit Y ≫ b))).left ^ (1 : ℤ) * h (r ≫ (y * (toUnit Y ≫ a))).left ^ (-1 : ℤ) *
    h (r ≫ toUnit Y ≫ a).left ^ (1 : ℤ) * h (r ≫ toUnit Y ≫ b).left ^ (-1 : ℤ) = _
  simp only [MonObj.comp_mul, comp_toUnit_assoc, zpow_neg, zpow_one]
end GlobalTheory.CoordCompare
