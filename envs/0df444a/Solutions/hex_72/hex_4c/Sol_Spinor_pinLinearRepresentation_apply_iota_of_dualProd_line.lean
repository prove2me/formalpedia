-- Prove2me | solution 1 for Spinor.pinLinearRepresentation_apply_iota_of_dualProd_line
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:15:33.280059+00:00
-- url     : https://prove2.me/submissions/33b30202-cb06-459c-80df-1b24f9b6a7b3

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
import Theorems.hex_77.hex_c8.Thm_Spinor_pinLinearRepresentation_apply_iota_of_dualProd_neg_dual_eq_one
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
    (a : Kˣ) (d : Module.Dual K K) (u : K) :
    pinLinearRepresentation (Q := QuadraticForm.dualProd K K)
        (pinIotaOfQuadraticEqNegOne (Q := QuadraticForm.dualProd K K)
          (-(((a : K)⁻¹) • (LinearMap.id : Module.Dual K K)), (a : K))
          (by simp [QuadraticForm.dualProd]))
        (d, u) =
      (-((u / ((a : K) ^ 2)) : K) • (LinearMap.id : Module.Dual K K), -((a : K) ^ 2) * d 1) := by
  rw [pinLinearRepresentation_apply_iota_of_dualProd_neg_dual_eq_one
    (K := K) (W := K) (f := ((a : K)⁻¹) • (LinearMap.id : Module.Dual K K))
    (w := (a : K)) (by simp) (d := d) (u := u)]
  have hd : ∀ x : K, d x = d 1 * x := by
    intro x
    have h := congrArg (fun e : Module.Dual K K => e x) (dualMap_eq_smul_id (K := K) d)
    simpa [LinearMap.id_apply, smul_eq_mul, mul_comm, mul_left_comm, mul_assoc] using h
  apply Prod.ext
  · apply LinearMap.ext
    intro y
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul,
      div_eq_mul_inv]
    rw [hd (a : K), hd y]
    field_simp [a.ne_zero]
    ring
  · rw [hd (a : K)]
    simp only [LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul]
    field_simp [a.ne_zero]
    ring
end Spinor
