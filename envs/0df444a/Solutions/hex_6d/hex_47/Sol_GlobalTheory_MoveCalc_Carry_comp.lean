-- Prove2me | solution 1 for GlobalTheory.MoveCalc.Carry.comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T11:09:13.566264+00:00
-- url     : https://prove2.me/submissions/8b8c24f4-5d9c-4e9d-ab56-0227793c2fdb

import Mathlib
import Definitions.hex_8a.hex_7f.Def_Formalism_LocalToGlobal_ProjectiveLattices_NormsFree
import Definitions.hex_e8.hex_51.Def_Formalism_LocalToGlobal_ProjectiveLattices_RegPFree
import Definitions.hex_bf.hex_79.Def_Formalism_LocalToGlobal_ProjectiveLattices_RegQFree
import Definitions.hex_18.hex_dd.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThShort
import Definitions.hex_ca.hex_b5.Def_Formalism_LocalToGlobal_ProjectiveLattices_LiftLaSpec
import Definitions.hex_2f.hex_fe.Def_Formalism_LocalToGlobal_ProjectiveLattices_IsGenFrGenFr
import Definitions.hex_62.hex_df.Def_Formalism_LocalToGlobal_ProjectiveLattices_ChartDirectionsIntegral
import Definitions.hex_10.hex_ad.Def_Formalism_LocalToGlobal_ProjectiveLattices_AllTest
import Definitions.hex_80.hex_d5.Def_Formalism_LocalToGlobal_ProjectiveLattices_IsLevMove
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_db.hex_7c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabComp
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_ce.hex_b7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PullCub
import Definitions.hex_46.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DivCalc
import Definitions.hex_39.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaCore
import Definitions.hex_ef.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsoEqOfMapsAlongSection
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_c3.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FramedPointMoveCalculus
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.MoveCalc
variable {X Y Y' Y'' : Scheme.{0}} {L : LB X} {F : X ⟶ X}
namespace GlobalTheory.MoveCalc
namespace Carry
theorem _root_.solution (hL : L.IsLB) {F' : X ⟶ X} {w : LB.Iso L (L.pull F)} {w' : LB.Iso L (L.pull F')}
    {w'' : LB.Iso L (L.pull (F ≫ F'))} (T : Tri w' w w'') {p : Y ⟶ X} {p' : Y' ⟶ X} {p'' : Y'' ⟶ X}
    {pm : Y ⟶ Y'} {pm' : Y' ⟶ Y''} (hpm : pm ≫ p' = p ≫ F) {a : Fam L p} {a' : Fam L p'} {a'' : Fam L p''}
    (h : Carry w pm a a') (h' : Carry w' pm' a' a'') : Carry w'' (pm ≫ pm') a a'' := by
  intro Z r z i j hi hj
  obtain ⟨k, hk⟩ := exists_chart hL (F (p (r z)))
  have e : p' (pm (r z)) = F (p (r z)) := congrArg (fun g : Y ⟶ X => g (r z)) hpm
  have A := h' Z (r ≫ pm) z i k (by show F' (p' (pm (r z))) ∈ _; rw [e]; exact hi)
    (by show p' (pm (r z)) ∈ _; rw [e]; exact hk)
  rw [← Category.assoc, A, h Z r z k j hk hj, T Z (r ≫ p) z i k j hi hk hj, Units.val_mul, _root_.mul_assoc,
    Category.assoc r pm p', hpm, Category.assoc r p F]
end Carry
end GlobalTheory.MoveCalc
