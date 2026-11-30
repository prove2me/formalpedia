-- Prove2me | solution 1 for GlobalTheory.Dict.Lift.val_pull_g
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T07:00:49.632138+00:00
-- url     : https://prove2.me/submissions/8ef5d8f2-2766-4bd2-bd21-1ca40d410112

import Mathlib
import Definitions.hex_04.hex_70.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsBaseClassLevelAdapted
import Definitions.hex_5a.hex_48.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspFree
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_73.hex_b3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_AnChartAsm
import Definitions.hex_13.hex_15.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsLiftOfProjective
import Definitions.hex_57.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HermitianFormAtFrameLaws
import Definitions.hex_58.hex_30.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TopLePreimageOfValAtNeZero
import Definitions.hex_67.hex_39.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsHolToFibPtAndCompFibre
import Definitions.hex_33.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsDerivAt0OfIsPullback
import Definitions.hex_f4.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_VerticalDerivativeInCoordinates
import Definitions.hex_8e.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_AnFibLift
import Theorems.hex_79.hex_ee.Thm_GlobalTheory_Dict_Lift_val_res
import Theorems.hex_8e.hex_7c.Thm_GlobalTheory_Dict_Lift_val_pullU
import Theorems.hex_a3.hex_ae.Thm_P2M_GlobalTheory_valAt__units_prod_4b684ea369c1
import Theorems.hex_2b.hex_c8.Thm_P2M_GlobalTheory_valAt__units_zpow_e1282b23a243
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level
open GlobalTheory.SW hiding Level
open Formalism.L2.Pj Formalism.L2.PjFree
open scoped ComplexConjugate Classical
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Dict
open GlobalTheory GlobalTheory.Dict GlobalTheory.Dict.Lift
variable {X Y : Scheme.{0}}
namespace GlobalTheory.Dict.Lift
theorem _root_.solution (x : Sp ℂ ⟶ Y) (L : LB X) (φ : Y ⟶ X) (a b : L.ι)
    (h : ⊤ ≤ x ⁻¹ᵁ ((L.pull φ).U (fun _ => a) ⊓ (L.pull φ).U (fun _ => b))) :
    valAt' x ((L.pull φ).U (fun _ => a) ⊓ (L.pull φ).U (fun _ => b)) ((L.pull φ).g (fun _ => a) (fun _ => b)).val =
      valAt' (x ≫ φ) (L.U a ⊓ L.U b) (L.g a b).val := by
  refine (valAt'_units_prod x h _ _).trans ?_
  rw [Fintype.prod_unique]
  refine (valAt'_units_zpow x h _ 1).trans ?_
  rw [zpow_one]
  exact (val_res x _ _ h).trans (val_pullU x φ (L.U a ⊓ L.U b) (L.g a b))
end GlobalTheory.Dict.Lift
