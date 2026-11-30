-- Prove2me | solution 1 for GlobalTheory.TorsionGen.ratio_translate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T03:35:41.090067+00:00
-- url     : https://prove2.me/submissions/dd7560ec-c842-4344-a66d-00556bfb1be3

import Mathlib
import Definitions.hex_0c.hex_c7.Def_ReciprocityTheory_DualLattices_TowerZeroSurjective
import Definitions.hex_f4.hex_79.Def_ReciprocityTheory_DualLattices_LinPairStatement
import Definitions.hex_59.hex_e7.Def_ReciprocityTheory_DualLattices_SubMemOfCompat
import Definitions.hex_ac.hex_23.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_UniversalCharts_LePreimageOfNil
import Definitions.hex_e6.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RosVal
import Definitions.hex_11.hex_56.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_Biextensions_GenericFiberCubeInclusion
import Definitions.hex_77.hex_0c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_AlWellDefSt
import Definitions.hex_67.hex_de.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Clauses
import Definitions.hex_cd.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ProdCocycleMul
import Theorems.hex_0a.hex_75.Thm_GlobalTheory_TorsionGen_prod_cocycle_mul
import Theorems.hex_45.hex_93.Thm_GlobalTheory_TorsionGen_prod_interchange

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct IsLocalRing Matrix CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj ReciprocityTheory.PGsh ReciprocityTheory.PGsh.Up ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Be2 ReciprocityTheory.ChartRestriction.G.Chart
open scoped CategoryTheory.Obj CategoryTheory.MonObj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.TorsionGen
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {A U : Type} [CommGroup A] [CommGroup U]
namespace GlobalTheory.TorsionGen
theorem _root_.solution (t₁ t₂ : A → A → A → U)
    (coc : ∀ x y y' y'', t₂ x (y * y') y'' * t₂ x y y' = t₂ x y (y' * y'') * t₂ x y' y'')
    (sym : ∀ x y y', t₂ x y y' = t₂ x y' y)
    (ic : ∀ x x' y y', t₁ x x' (y * y') * t₂ x y y' * t₂ x' y y' = t₂ (x * x') y y' * t₁ x x' y * t₁ x x' y')
    (x a y : A) (n : ℕ) (hx : x ^ n = 1) (hy : y ^ n = 1)
    (h : ∏ k ∈ Finset.range n, t₁ (x ^ k) x y = ∏ k ∈ Finset.range n, t₂ x (y ^ k) y) :
    (∏ k ∈ Finset.range n, t₂ x ((a * y) ^ k) (a * y)) * (∏ k ∈ Finset.range n, t₁ (x ^ k) x (a * y))⁻¹ =
      (∏ k ∈ Finset.range n, t₂ x (a ^ k) a) * (∏ k ∈ Finset.range n, t₁ (x ^ k) x a)⁻¹ := by
  have e₁ := prod_cocycle_mul (t₂ x) (coc x) (sym x) a y n
  have e₂ := prod_interchange t₁ t₂ ic x a y n
  have e₃ := coc x (a ^ n) 1 1
  rw [hy] at e₁
  rw [hx] at e₂
  rw [_root_.mul_one, _root_.mul_one] at e₃
  apply Additive.ofMul.injective
  have a₁ := congrArg Additive.ofMul e₁
  have a₂ := congrArg Additive.ofMul e₂
  have a₃ := congrArg Additive.ofMul e₃
  have a₄ := congrArg Additive.ofMul h
  simp only [ofMul_mul, ofMul_inv] at a₁ a₂ a₃ a₄ ⊢
  linear_combination (norm := abel) a₁ - a₂ + a₃ - a₄
end GlobalTheory.TorsionGen
