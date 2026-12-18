-- Prove2me | solution 1 for GlobalTheory.T.eq_of_nsmul_eq_of_eq_closedPoint_dualNumbers
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-18T00:39:41.247829+00:00
-- url     : https://prove2.me/submissions/8d18adc2-f626-493c-8b0a-2e756bd048f6

import Mathlib
import Definitions.hex_74.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfNsmulEqOfEqClosedPointDualNumbers
import Definitions.hex_5a.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasRigidCoords
import Definitions.hex_f3.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfNsmulEqOfEqClosedPointDualNumbersStatement
import Theorems.hex_84.hex_36.Thm_GlobalTheory_UCanon_eq_of_pow_eq_of_eq_at_closed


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
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.UChart GlobalTheory.UCanon
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k : Type) [Field k] (B : Over (Sp (DualNumber k))) [GrpObj B], IsAbelianScheme B → ∀ n : ℕ, (n : k) ≠ 0 → ∀ x x' : 𝟙_ (Over (Sp (DualNumber k))) ⟶ B, x ^ n = x' ^ n → spMap (TrivSqZeroExt.fstHom k k k).toRingHom ≫ x.left = spMap (TrivSqZeroExt.fstHom k k k).toRingHom ≫ x'.left → x = x' := by
  first | exact @GlobalTheory.UCanon.eq_of_pow_eq_of_eq_at_closed | exact GlobalTheory.UCanon.eq_of_pow_eq_of_eq_at_closed | (intros; apply GlobalTheory.UCanon.eq_of_pow_eq_of_eq_at_closed <;> assumption)
end _root_.GlobalTheory.T
