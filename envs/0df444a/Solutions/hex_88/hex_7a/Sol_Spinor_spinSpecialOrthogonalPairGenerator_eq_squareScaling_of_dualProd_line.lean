-- Prove2me | solution 1 for Spinor.spinSpecialOrthogonalPairGenerator_eq_squareScaling_of_dualProd_line
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:18:19.850995+00:00
-- url     : https://prove2.me/submissions/4c48e809-88ac-4817-adb6-eae9812e7165

import Definitions.hex_3d.hex_cc.Def_Spinor_SpinRep
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Data.Finset.NoncommProd
import Mathlib.LinearAlgebra.Basis.Fin
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Transvection.Basic
import Definitions.hex_ee.hex_dc.Def_Spinor_OrthogonalAction
import Theorems.hex_87.hex_87.Thm_Spinor_spinSpecialOrthogonalPairGenerator_dualProd_line_eq_squareScaling
import Theorems.hex_d9.hex_b5.Thm_Spinor_dualProd_line_eq_neg_inv_smul_id_of_eq_neg_one
import Theorems.hex_36.hex_6a.Thm_QuadraticForm_isTotallyIsotropic_bot
import Theorems.hex_d4.hex_d5.Thm_Spinor_spinRepresentation_apply
import Theorems.hex_20.hex_1e.Thm_Spinor_spinRepresentation_eq_one_iff
attribute [local simp] QuadraticForm.isTotallyIsotropic_bot
attribute [local simp] Spinor.spinRepresentation_apply
attribute [local simp] Spinor.spinRepresentation_eq_one_iff



set_option autoImplicit false
open Spinor
universe uR uM
variable {R : Type uR} [CommRing R]
variable {M : Type uM} [AddCommGroup M] [Module R M]
variable (Q : QuadraticForm R M) [Invertible (2 : R)]
variable {K : Type*} [Field K] [Invertible (2 : K)]
namespace Spinor
theorem _root_.solution
    {d₁ d₂ : Module.Dual K K} {u₁ u₂ : K}
    (h₁ : QuadraticForm.dualProd K K (d₁, u₁) = -1)
    (h₂ : QuadraticForm.dualProd K K (d₂, u₂) = -1) :
    ∃ t : Kˣ,
      spinSpecialOrthogonalPairGenerator (Q := QuadraticForm.dualProd K K)
          (d₁, u₁) (d₂, u₂) h₁ h₂ =
        dualProdSpecialOrthogonalOfLinearEquiv (K := K) (W := K)
          (LinearEquiv.smulOfUnit (t ^ 2)) := by
  obtain ⟨hu₁, hd₁⟩ := dualProd_line_eq_neg_inv_smul_id_of_eq_neg_one (K := K) (d := d₁)
    (u := u₁) h₁
  obtain ⟨hu₂, hd₂⟩ := dualProd_line_eq_neg_inv_smul_id_of_eq_neg_one (K := K) (d := d₂)
    (u := u₂) h₂
  let a : Kˣ := Units.mk0 u₁ hu₁
  let b : Kˣ := Units.mk0 u₂ hu₂
  refine ⟨a / b, ?_⟩
  subst d₁ d₂
  have h₁canon :
      h₁ =
        (by
          simp [QuadraticForm.dualProd, hu₁] :
          QuadraticForm.dualProd K K (-(u₁⁻¹ • (LinearMap.id : Module.Dual K K)), u₁) = -1) :=
    Subsingleton.elim _ _
  have h₂canon :
      h₂ =
        (by
          simp [QuadraticForm.dualProd, hu₂] :
          QuadraticForm.dualProd K K (-(u₂⁻¹ • (LinearMap.id : Module.Dual K K)), u₂) = -1) :=
    Subsingleton.elim _ _
  cases h₁canon
  cases h₂canon
  simpa [a, b] using
    (spinSpecialOrthogonalPairGenerator_dualProd_line_eq_squareScaling (K := K) (a := a)
      (b := b))
end Spinor
