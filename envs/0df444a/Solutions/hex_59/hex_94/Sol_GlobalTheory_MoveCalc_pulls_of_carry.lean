-- Prove2me | solution 1 for GlobalTheory.MoveCalc.pulls_of_carry
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T09:10:54.935942+00:00
-- url     : https://prove2.me/submissions/d73585ae-e862-4ad5-ae74-27d57e19919c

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
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.MoveCalc
variable {X Y Y' Y'' : Scheme.{0}} {L : LB X} {F : X ⟶ X}
namespace GlobalTheory.MoveCalc
theorem _root_.solution (hL : L.IsLB) {w : LB.Iso L (L.pull F)} {Y₂ Y₂' : Scheme.{0}} {p : Y ⟶ X} {p' : Y' ⟶ X}
    {p₂ : Y₂ ⟶ X} {p₂' : Y₂' ⟶ X} {pm : Y ⟶ Y'} {pm₂ : Y₂ ⟶ Y₂'} {q : Y₂ ⟶ Y} {σ : Y₂' ⟶ Y₂}
    (hσ : σ ≫ pm₂ = 𝟙 _) (h₂ : pm₂ ≫ p₂' = p₂ ≫ F) (hq : q ≫ p = p₂)
    {a : Fam L p} {a' : Fam L p'} {b : Fam L p₂} {b' : Fam L p₂'}
    (ha : Carry w pm a a') (hb : Carry w pm₂ b b') (h : Pulls q a b) : Pulls (σ ≫ q ≫ pm) a' b' := by
  intro Z r z i hi
  obtain ⟨j, hj⟩ := exists_chart hL (p₂ (σ (r z)))
  have e : σ ≫ p₂ ≫ F = p₂' := by rw [← h₂, ← Category.assoc, hσ, Category.id_comp]
  have hi' : F (p₂ (σ (r z))) ∈ L.U i := by
    rw [← e] at hi
    exact hi
  have e' : p (q (σ (r z))) = p₂ (σ (r z)) := congrArg (fun g : Y₂ ⟶ X => g (σ (r z))) hq
  have A := ha Z ((r ≫ σ) ≫ q) z i j (by show F (p (q (σ (r z)))) ∈ _; rw [e']; exact hi')
    (by show p (q (σ (r z))) ∈ _; rw [e']; exact hj)
  have B := hb Z (r ≫ σ) z i j hi' hj
  rw [h Z (r ≫ σ) z j hj, Category.assoc (r ≫ σ) q p, hq, ← B, Category.assoc r σ pm₂, hσ, Category.comp_id] at A
  rw [← A]
  simp only [Category.assoc]
end GlobalTheory.MoveCalc
