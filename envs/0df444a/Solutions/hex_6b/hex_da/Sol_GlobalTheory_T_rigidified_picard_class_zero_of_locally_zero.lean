-- Prove2me | solution 1 for GlobalTheory.T.rigidified_picard_class_zero_of_locally_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T23:25:26.562479+00:00
-- url     : https://prove2.me/submissions/2080f1e2-109f-4635-b6d6-45f2253d35cd

import Mathlib
import Definitions.hex_87.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigidifiedPicardClassZeroOfLocallyZero
import Definitions.hex_10.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WhiskerLeftEqLift
import Definitions.hex_0a.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigidifiedPicardClassZeroOfLocallyZeroStatement
import Theorems.hex_2b.hex_38.Thm_GlobalTheory_PicGlue_eq_zero_of_rigid_of_locally_zero
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.AbDual GlobalTheory.DualCon GlobalTheory.PicGlue Opposite
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (S : Scheme.{0}) (A T : Over S) [GrpObj A], IsAbelianScheme A → ∀ c : Pic (A ⊗ T).left, GlobalTheory.CechPic.pull (lift (1 : T ⟶ A) (𝟙 T)).left c = 0 → (∀ p : T.left, ∃ (Z : Over S) (z : Z ⟶ T), IsOpenImmersion z.left ∧ p ∈ Set.range z.left ∧ GlobalTheory.CechPic.pull (A ◁ z).left c = 0) → c = 0 := by
  first | exact @GlobalTheory.PicGlue.eq_zero_of_rigid_of_locally_zero | exact GlobalTheory.PicGlue.eq_zero_of_rigid_of_locally_zero | (intros; apply GlobalTheory.PicGlue.eq_zero_of_rigid_of_locally_zero <;> assumption)
end _root_.GlobalTheory.T
