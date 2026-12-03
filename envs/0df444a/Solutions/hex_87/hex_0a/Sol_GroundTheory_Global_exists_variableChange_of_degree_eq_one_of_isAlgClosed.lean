-- Prove2me | solution 1 for GroundTheory.Global.exists_variableChange_of_degree_eq_one_of_isAlgClosed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T01:24:39.940549+00:00
-- url     : https://prove2.me/submissions/5ff34ab9-1e61-45fd-8700-4a0a7152fa7c

import Mathlib
import Definitions.hex_84.hex_6c.Def_GroundTheory_GlobalFields_ComplexMultiplication_InseparableFrobeniusFactor
import Definitions.hex_af.hex_aa.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_IsogenyRamification
import Definitions.hex_38.hex_ef.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DivisorsTranslate
import Definitions.hex_bb.hex_d1.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DivisorsValuation
import Definitions.hex_ca.hex_7c.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DivisorsPic
import Definitions.hex_17.hex_24.Def_GroundTheory_GlobalFields_ComplexMultiplication_VariableChangePoints
import Definitions.hex_0b.hex_8b.Def_GroundTheory_GlobalFields_ComplexMultiplication_DualDescentBase
import Definitions.hex_7a.hex_1c.Def_GroundTheory_GlobalFields_ComplexMultiplication_IsogenyDegreeOne
import Theorems.hex_5e.hex_1c.Thm_GroundTheory_Global_eq_zero_of_algebraMap_add_mul_genY
import Theorems.hex_e3.hex_c1.Thm_GroundTheory_Global_eq_of_equation_genX_genY
import Theorems.hex_fc.hex_2c.Thm_GroundTheory_Global_valuationPoint_genY_le_one
import Theorems.hex_3f.hex_85.Thm_GroundTheory_Global_exists_eq_linear_of_valuation
import Theorems.hex_4c.hex_1e.Thm_GroundTheory_Global_exists_eq_genY_form_of_valuation
import Theorems.hex_3f.hex_c0.Thm_GroundTheory_Arith_Abelian_Isogeny_comap_genX
import Theorems.hex_54.hex_06.Thm_GroundTheory_Arith_Abelian_Isogeny_comap_genY
import Theorems.hex_30.hex_75.Thm_GroundTheory_Arith_Abelian_Isogeny_ramIdx_mul_card_ker
import Theorems.hex_24.hex_5e.Thm_GroundTheory_Arith_Abelian_Isogeny_valuationPoint_comap
import Theorems.hex_22.hex_95.Thm_GroundTheory_Arith_Abelian_algebraMap_C_functionField
import Theorems.hex_f7.hex_e9.Thm_GroundTheory_Arith_Abelian_genX_eq
import Theorems.hex_3d.hex_f8.Thm_GroundTheory_Arith_Abelian_genY_sq_add
import Theorems.hex_05.hex_99.Thm_GroundTheory_Arith_Abelian_valuationInfty_genX
import Theorems.hex_04.hex_9f.Thm_GroundTheory_Arith_Abelian_valuationInfty_genY
import Theorems.hex_8d.hex_f8.Thm_GroundTheory_Arith_Abelian_xOf_neg
import Theorems.hex_d2.hex_84.Thm_GroundTheory_Arith_Abelian_xOf_some
import Theorems.hex_20.hex_85.Thm_GroundTheory_FunctionField_Place_ordHom_apply
import Theorems.hex_77.hex_e4.Thm_GroundTheory_Global_variableChangePoint_zero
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
attribute [local simp] GroundTheory.FunctionField.Place.ordHom_apply
attribute [local simp] GroundTheory.Global.variableChangePoint_zero



set_option autoImplicit false
open GroundTheory GroundTheory.Global
open Polynomial WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Affine.CoordinateRing
  IsDedekindDomain WithZero IntermediateField GroundTheory.Arith.Abelian
universe u
variable {F : Type u} [Field F] [IsAlgClosed F] [DecidableEq F] {A B : WeierstrassCurve F}
  [A.IsElliptic] [B.IsElliptic]
namespace GroundTheory.Global
theorem _root_.solution (ψ : Isogeny A B)
    (h : ψ.degree = 1) : ∃ C : VariableChange F, C • B = A := by
  have hmul := ψ.ramIdx_mul_card_ker
  rw [h] at hmul
  have hram : ψ.ramIdx = 1 := (mul_eq_one.mp hmul).1
  have hbot : ψ.pointHom.ker = ⊥ := AddSubgroup.card_eq_one.mp (mul_eq_one.mp hmul).2
  have hne : ∀ R : A.toAffine.Point, R ≠ 0 → ψ.pointMap R ≠ 0 := by
    intro R hR h0
    have hR' : R ∈ ψ.pointHom.ker := by
      rw [AddMonoidHom.mem_ker, Isogeny.pointHom_apply]; exact h0
    rw [hbot, AddSubgroup.mem_bot] at hR'
    exact hR hR'
  have hval : ∀ (R : A.toAffine.Point) (f : B.toAffine.FunctionField),
      valuationPoint A R (ψ.comap f) = valuationPoint B (ψ.pointMap R) f := by
    intro R f
    rw [ψ.valuationPoint_comap, hram, pow_one]
  have h0 : ψ.pointMap 0 = 0 := map_zero ψ.pointHom
  have hinf : ∀ f : B.toAffine.FunctionField, valuationInfty A (ψ.comap f) = valuationInfty B f := by
    intro f
    rw [← valuationPoint_zero_eq, hval, h0, valuationPoint_zero_eq]
  obtain ⟨α, β, hα, hf⟩ := exists_eq_linear_of_valuation (W := A) (f := ψ.comap (genX B))
    (fun R hR => by rw [hval]; exact valuationPoint_genX_le_one (hne R hR))
    (by rw [hinf, valuationInfty_genX B])
  obtain ⟨γ, δ, ε, hγ, hg⟩ := exists_eq_genY_form_of_valuation (W := A) (g := ψ.comap (genY B))
    (fun R hR => by rw [hval]; exact valuationPoint_genY_le_one (hne R hR))
    (by rw [hinf, valuationInfty_genY B])
  set ι := algebraMap F A.toAffine.FunctionField with hι
  have hx : ψ.x = ι α * genX A + ι β := by rw [← ψ.comap_genX]; exact hf
  have hy : ψ.y = ι γ * genY A + ι δ * genX A + ι ε := by rw [← ψ.comap_genY]; exact hg
  have hN := ψ.nonsingular
  have eB := (equation_iff _ _).mp hN.1
  rw [hx, hy] at eB
  simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂,
    WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆] at eB
  have eA := genY_sq_add A

  have hc3 : γ ^ 2 = α ^ 3 := by
    set P : F[X] := C (γ ^ 2 - α ^ 3) * X ^ 3 +
      C (γ ^ 2 * A.a₂ + δ ^ 2 + B.a₁ * α * δ - 3 * α ^ 2 * β - B.a₂ * α ^ 2) * X ^ 2 +
      C (γ ^ 2 * A.a₄ + 2 * δ * ε + B.a₁ * (α * ε + β * δ) + B.a₃ * δ - 3 * α * β ^ 2 -
        2 * B.a₂ * α * β - B.a₄ * α) * X +
      C (γ ^ 2 * A.a₆ + ε ^ 2 + B.a₁ * β * ε + B.a₃ * ε - β ^ 3 - B.a₂ * β ^ 2 - B.a₄ * β - B.a₆)
      with hP
    set Q : F[X] := C (2 * γ * δ + B.a₁ * γ * α - γ ^ 2 * A.a₁) * X +
      C (2 * γ * ε + B.a₁ * γ * β + B.a₃ * γ - γ ^ 2 * A.a₃) with hQ
    have key : algebraMap F[X] A.toAffine.FunctionField P +
        algebraMap F[X] A.toAffine.FunctionField Q * genY A = 0 := by
      simp only [hP, hQ, map_add, map_mul, map_pow, algebraMap_C_functionField, ← genX_eq, map_sub,
        map_ofNat]
      linear_combination eB - ι γ ^ 2 * eA
    have c3 := congrArg (Polynomial.coeff · 3) (eq_zero_of_algebraMap_add_mul_genY A key).1
    simp [hP, coeff_X_pow, -map_sub] at c3
    linear_combination c3
  have hu2 : (α / γ) ^ 2 * α = 1 := by
    field_simp
    linear_combination -hc3
  have hu3 : (α / γ) ^ 3 * γ = 1 := by
    field_simp
    linear_combination -hc3
  have hδ : ι (δ / α) * ι α = ι δ := by rw [← map_mul, div_mul_cancel₀ δ hα]
  have hu2' : ι (α / γ) ^ 2 * ι α = 1 := by rw [← map_pow, ← map_mul, hu2, map_one]
  have hu3' : ι (α / γ) ^ 3 * ι γ = 1 := by rw [← map_pow, ← map_mul, hu3, map_one]
  let Cv : VariableChange F := ⟨Units.mk0 (γ / α) (div_ne_zero hγ hα), β, δ / α, ε⟩
  refine ⟨Cv, eq_of_equation_genX_genY A ?_⟩
  have hV := (nonsingular_variableChange (Cv.map ι) (B.baseChange A.toAffine.FunctionField) hN).1
  have hcurve : (Cv.map ι) • (B.baseChange A.toAffine.FunctionField) =
      (Cv • B).baseChange A.toAffine.FunctionField :=
    map_variableChange B Cv ι
  rw [hcurve] at hV
  have hX : (↑(Cv.map ι).u⁻¹ : A.toAffine.FunctionField) ^ 2 * (ψ.x - (Cv.map ι).r) = genX A := by
    show ι ((γ / α)⁻¹) ^ 2 * (ψ.x - ι β) = genX A
    rw [hx, inv_div]
    linear_combination genX A * hu2'
  have hY : (↑(Cv.map ι).u⁻¹ : A.toAffine.FunctionField) ^ 3 *
      (ψ.y - (Cv.map ι).s * (ψ.x - (Cv.map ι).r) - (Cv.map ι).t) = genY A := by
    show ι ((γ / α)⁻¹) ^ 3 * (ψ.y - ι (δ / α) * (ψ.x - ι β) - ι ε) = genY A
    rw [hx, hy, inv_div]
    linear_combination genY A * hu3' - ι (α / γ) ^ 3 * genX A * hδ
  rw [hX, hY] at hV
  exact hV
end GroundTheory.Global
