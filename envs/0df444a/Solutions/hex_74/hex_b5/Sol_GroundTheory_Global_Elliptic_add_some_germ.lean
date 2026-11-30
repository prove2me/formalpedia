-- Prove2me | solution 1 for GroundTheory.Global.Elliptic.add_some_germ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T09:50:22.181318+00:00
-- url     : https://prove2.me/submissions/dbcea0f9-68cd-4b42-9627-bd6951aa64c9

import Mathlib
import Definitions.hex_e0.hex_0d.Def_GroundTheory_GlobalFields_ComplexMultiplication_AnalyticAlgebraicGerm
import Definitions.hex_71.hex_5e.Def_GroundTheory_GlobalFields_ComplexMultiplication_UniformizationGroup
import Definitions.hex_bd.hex_98.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DualIsogeny
import Definitions.hex_d9.hex_bb.Def_GroundTheory_GlobalFields_ComplexMultiplication_AnalyticAlgebraicPoints
import Theorems.hex_be.hex_66.Thm_P2M_GroundTheory_Global_Elliptic_mk__eq_mk__iff_ef5a92eae359
import Theorems.hex_25.hex_70.Thm_GroundTheory_Global_Elliptic_coords_of_add_some
import Theorems.hex_8d.hex_f8.Thm_GroundTheory_Arith_Abelian_xOf_neg
import Theorems.hex_d2.hex_84.Thm_GroundTheory_Arith_Abelian_xOf_some
import Theorems.hex_01.hex_f9.Thm_GroundTheory_Global_Elliptic_IsPeriodic_sub
import Theorems.hex_52.hex_dd.Thm_GroundTheory_Global_Elliptic_germ_div
import Theorems.hex_82.hex_8d.Thm_GroundTheory_Global_Elliptic_germ_sub
import Theorems.hex_e9.hex_bd.Thm_GroundTheory_Global_Elliptic_torusEquivPoint_mk
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.Abelian.xOf_neg
attribute [local simp] GroundTheory.Arith.Abelian.xOf_some
attribute [local simp] GroundTheory.Global.Elliptic.torusEquivPoint_mk



set_option autoImplicit false
open Filter Topology Set Polynomial WeierstrassCurve.Affine GroundTheory.Arith.Abelian
open scoped PeriodPair
noncomputable section
open GroundTheory GroundTheory.Global
open GroundTheory.Global.Elliptic
variable {W : WeierstrassCurve ℂ}
namespace GroundTheory.Global.Elliptic
theorem _root_.solution {x₁ y₁ x₂ y₂ x₃ y₃ : ℂ → ℂ} (m₁ : Meromorphic x₁) (n₁ : Meromorphic y₁)
    (m₂ : Meromorphic x₂) (n₂ : Meromorphic y₂) (m₃ : Meromorphic x₃) (n₃ : Meromorphic y₃)
    {h₁ : (W.baseChange MeroField).toAffine.Nonsingular (germ x₁) (germ y₁)}
    {h₂ : (W.baseChange MeroField).toAffine.Nonsingular (germ x₂) (germ y₂)}
    {h₃ : (W.baseChange MeroField).toAffine.Nonsingular (germ x₃) (germ y₃)}
    (hx : germ x₁ ≠ germ x₂)
    (hpt : ∀ᶠ z in codiscrete ℂ, ∃ (k₁ : W.toAffine.Nonsingular (x₁ z) (y₁ z))
      (k₂ : W.toAffine.Nonsingular (x₂ z) (y₂ z)) (k₃ : W.toAffine.Nonsingular (x₃ z) (y₃ z)),
      Point.some _ _ k₁ + Point.some _ _ k₂ = Point.some _ _ k₃) :
    Point.some _ _ h₁ + Point.some _ _ h₂ = Point.some _ _ h₃ := by
  have hne : ∀ᶠ z in codiscrete ℂ, x₁ z - x₂ z ≠ 0 := by
    refine eventually_ne_zero_codiscrete (m₁.sub m₂) fun h ↦ hx ?_
    rw [germ_eq_germ_iff m₁ m₂, Filter.eventuallyEq_iff_sub]
    exact h
  set ℓ : ℂ → ℂ := fun z ↦ (y₁ z - y₂ z) / (x₁ z - x₂ z)
  have mℓ : Meromorphic ℓ := (n₁.sub n₂).div (m₁.sub m₂)
  have hℓ : germ ℓ = (germ y₁ - germ y₂) / (germ x₁ - germ x₂) := by
    rw [← germ_sub n₁ n₂, ← germ_sub m₁ m₂, ← germ_div (n₁.sub n₂) (m₁.sub m₂)]
    rfl
  have hxy : ¬(germ x₁ = germ x₂ ∧ germ y₁ = (W.baseChange MeroField).toAffine.negY (germ x₂) (germ y₂)) :=
    fun h ↦ hx h.1
  rw [Point.add_some hxy, Point.some.injEq, slope_of_X_ne hx, ← hℓ, ← mkₐ_eq_germ m₁,
    ← mkₐ_eq_germ m₂, ← mkₐ_eq_germ n₁, ← mkₐ_eq_germ mℓ, ← mkₐ_eq_germ m₃, ← mkₐ_eq_germ n₃]
  have e := baseChange_addX (W' := W) (Ideal.Quotient.mkₐ ℂ meroNull) (x₁ := mero x₁ m₁)
    (x₂ := mero x₂ m₂) (ℓ := mero ℓ mℓ)
  have e' := baseChange_addY (W' := W) (Ideal.Quotient.mkₐ ℂ meroNull) (x₁ := mero x₁ m₁)
    (x₂ := mero x₂ m₂) (y₁ := mero y₁ n₁) (ℓ := mero ℓ mℓ)
  rw [e, e', mkₐ_eq_mkₐ_iff, mkₐ_eq_mkₐ_iff]
  constructor
  · filter_upwards [hpt, hne] with z ⟨k₁, k₂, k₃, hz⟩ hz'
    obtain ⟨h1, -⟩ := coords_of_add_some (sub_ne_zero.1 hz') hz
    rw [coe_mero, h1]
    simp only [WeierstrassCurve.Affine.addX, WeierstrassCurve.baseChange, WeierstrassCurve.map_a₁,
      WeierstrassCurve.map_a₂, Subalgebra.coe_sub, Subalgebra.coe_add, Subalgebra.coe_mul,
      Subalgebra.coe_pow, Subalgebra.coe_algebraMap, Pi.sub_apply, Pi.add_apply, Pi.mul_apply,
      Pi.pow_apply, Pi.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply, ℓ, coe_mero]
  · filter_upwards [hpt, hne] with z ⟨k₁, k₂, k₃, hz⟩ hz'
    obtain ⟨-, h2⟩ := coords_of_add_some (sub_ne_zero.1 hz') hz
    rw [coe_mero, h2]
    simp only [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negY,
      WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.addX, WeierstrassCurve.baseChange,
      WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃,
      Subalgebra.coe_sub, Subalgebra.coe_add, Subalgebra.coe_mul, Subalgebra.coe_neg,
      Subalgebra.coe_pow, Subalgebra.coe_algebraMap, Pi.sub_apply, Pi.add_apply, Pi.mul_apply,
      Pi.neg_apply, Pi.pow_apply, Pi.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply, ℓ, coe_mero]
end GroundTheory.Global.Elliptic
