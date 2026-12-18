-- Prove2me | solution 1 for GlobalTheory.T.eq_of_prod_zpow_eq_balancedForms_basis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-18T01:41:22.323492+00:00
-- url     : https://prove2.me/submissions/f065c127-c956-45ce-ad31-c05e03eddbeb

import Mathlib
import Definitions.hex_f5.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfProdZpowEqBalancedFormsBasis
import Definitions.hex_5a.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasRigidCoords
import Definitions.hex_19.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExtId
import Definitions.hex_6d.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfProdZpowEqBalancedFormsBasisStatement
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_22.hex_54.Thm_GlobalTheory_BalMono_eq_of_prod_zpow_eq
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.UChart GlobalTheory.UCanon GlobalTheory.PolDeg GlobalTheory.TInj
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {E : Type} [Field E] [NumberField E] [IsCMField E] (H : Host E) (X : Type) [AddCommGroup X] [Module (𝓞 E) X] [Module.Free ℤ X] [Module.Finite ℤ X] (F : Type) [Field F] (I : Type) [Fintype I] (ε : Module.Basis I ℤ (balForms H.bar X)) (x y : I → F), (∀ i, x i ≠ 0) → (∀ i, y i ≠ 0) → (∀ a b, ∏ i, x i ^ (ε i : LinearMap.BilinForm ℤ X) a b = ∏ i, y i ^ (ε i : LinearMap.BilinForm ℤ X) a b) → x = y := by
  first | exact @GlobalTheory.BalMono.eq_of_prod_zpow_eq | exact GlobalTheory.BalMono.eq_of_prod_zpow_eq | (intros; apply GlobalTheory.BalMono.eq_of_prod_zpow_eq <;> assumption)
end _root_.GlobalTheory.T
