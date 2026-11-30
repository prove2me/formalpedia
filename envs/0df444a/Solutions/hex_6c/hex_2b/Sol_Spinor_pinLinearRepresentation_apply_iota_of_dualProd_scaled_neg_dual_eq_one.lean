-- Prove2me | solution 1 for Spinor.pinLinearRepresentation_apply_iota_of_dualProd_scaled_neg_dual_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:15:18.436836+00:00
-- url     : https://prove2.me/submissions/fd755fda-7894-4f6f-828f-31fcf53b7908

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
variable {K : Type*} [Field K]
variable {V : Type*} [AddCommGroup V] [Module K V]
variable (Q : QuadraticForm K V) [Invertible (2 : K)] [FiniteDimensional K V]
variable {W : Type*} [AddCommGroup W] [Module K W] [FiniteDimensional K W]
namespace Spinor
theorem _root_.solution
    (f : Module.Dual K W) (w : W) (hf : f w = 1) (c : Kˣ)
    (d : Module.Dual K W) (u : W) :
    pinLinearRepresentation (Q := QuadraticForm.dualProd K W)
        (pinIotaOfQuadraticEqNegOne (Q := QuadraticForm.dualProd K W)
          (-(((c : K)⁻¹) • f), (c : K) • w)
          (by simp [QuadraticForm.dualProd, hf]))
        (d, u) =
      (((d w - f u / ((c : K) ^ 2) : K) • f - d),
        -((((c : K) ^ 2) * d w - f u) : K) • w - u) := by
  rw [pinLinearRepresentation_apply_iota_of_dualProd_neg_dual_eq_one
    (K := K) (W := W) (f := ((c : K)⁻¹) • f) (w := (c : K) • w)
    (by simp [hf]) (d := d) (u := u)]
  apply Prod.ext
  · ext x
    simp [smul_eq_mul, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]
    field_simp [c.ne_zero]
  · simp [smul_eq_mul, div_eq_mul_inv, hf, mul_assoc, mul_left_comm, mul_comm]
    rw [smul_smul]
    congr 1
    field_simp [c.ne_zero]
end Spinor
