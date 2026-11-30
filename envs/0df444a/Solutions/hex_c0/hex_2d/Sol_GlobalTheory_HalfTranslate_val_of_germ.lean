-- Prove2me | solution 1 for GlobalTheory.HalfTranslate.val_of_germ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T01:39:42.162203+00:00
-- url     : https://prove2.me/submissions/03d0be92-70e9-4824-90ed-9fe31fa00488

import Mathlib
import Definitions.hex_1b.hex_02.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_SameObj
import Definitions.hex_01.hex_70.Def_Development_AbelianVarietyTheory_Statements_ThetaLevelCharacters_MemThetaLevelCharDimZero
import Definitions.hex_75.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_LevBasis
import Definitions.hex_6d.hex_9d.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_KeyFormulaPowOfKeyFormula
import Definitions.hex_67.hex_de.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Clauses
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_e5.hex_96.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_LineBundlePowSectionsEqThetaLevel
import Definitions.hex_46.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ConstOfNormPeriodic
import Definitions.hex_9a.hex_54.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ThetaNormalFormTranslateHalfPeriod
import Theorems.hex_6b.hex_c5.Thm_GlobalTheory_HalfTranslate_gs_eq_toStalk
import Theorems.hex_71.hex_b1.Thm_GlobalTheory_HalfTranslate_stalkMap_gs
import Theorems.hex_1d.hex_a7.Thm_GlobalTheory_HalfTranslate_le_isoChart
import Theorems.hex_fe.hex_f5.Thm_GlobalTheory_UnifCompare_injective
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.KeyPow GlobalTheory.KeyKa
open GlobalTheory.KeyEq
noncomputable section
open GlobalTheory GlobalTheory.HalfTranslate
open Matrix Complex
variable {X Y : Scheme.{0}}
variable {L : LB X} {L' : LB Y} {F : Y ⟶ X}
namespace GlobalTheory.HalfTranslate
theorem _root_.solution (w : LB.Iso L' (L.pull F)) {y : Sp ℂ ⟶ Y} {j : L.ι} {k : L'.ι} (hj : ⊤ ≤ (y ≫ F) ⁻¹ᵁ L.U j)
    (hk : ⊤ ≤ y ⁻¹ᵁ L'.U k) {s : Γ(X, L.U j)} {s' : Γ(Y, L'.U k)}
    (h : gs F (y pt) (L.U j) s = (gw w (𝟙 _) (y pt) j k).val * gs (𝟙 _) (y pt) (L'.U k) s') :
    valAt' (y ≫ F) (L.U j) s = isoVal w y j k * valAt' y (L'.U k) s' := by
  have k3 := le_isoChart hj hk
  have st : ∀ (U : Y.Opens) (_ : ⊤ ≤ y ⁻¹ᵁ U) (f : Γ(Y, U)),
      (y.stalkMap pt).hom (gs (𝟙 Y) (y pt) U f) = toStalk (valAt' y U f) := fun U hU f => by
    rw [stalkMap_gs y (𝟙 Y) pt U (hU trivial), Category.comp_id, gs_eq_toStalk _ _ hU]
  have e : (y.stalkMap pt).hom (gw w (𝟙 _) (y pt) j k).val = toStalk (isoVal w y j k) :=
    (congrArg _ (gs_unit (𝟙 Y) (y pt) _ (k3 trivial) _).symm).trans (st _ k3 _)
  have h1 := congrArg (y.stalkMap pt).hom h
  rw [map_mul, e, st _ hk, stalkMap_gs y F pt (L.U j) (hj trivial), gs_eq_toStalk _ _ hj, ← map_mul] at h1
  exact toStalk.injective h1
end GlobalTheory.HalfTranslate
