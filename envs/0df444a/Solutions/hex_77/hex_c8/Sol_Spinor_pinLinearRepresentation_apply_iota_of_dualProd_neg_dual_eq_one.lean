-- Prove2me | solution 1 for Spinor.pinLinearRepresentation_apply_iota_of_dualProd_neg_dual_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:01:07.535627+00:00
-- url     : https://prove2.me/submissions/293a5d30-1f9d-47d4-86c8-e86cf4a4d086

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
variable {K : Type*} [CommRing K]
variable {W : Type*} [AddCommGroup W] [Module K W]
variable [Invertible (2 : K)]
namespace Spinor
theorem _root_.solution
    (f : Module.Dual K W) (w : W) (hf : f w = 1)
    (d : Module.Dual K W) (u : W) :
    pinLinearRepresentation (Q := QuadraticForm.dualProd K W)
        (pinIotaOfQuadraticEqNegOne (Q := QuadraticForm.dualProd K W) (-f, w)
          (by simp [QuadraticForm.dualProd, hf]))
        (d, u) =
      (((d w - f u) : K) • f - d, -((d w - f u) : K) • w - u) := by
  have hraw :
      pinLinearRepresentation (Q := QuadraticForm.dualProd K W)
          (pinIotaOfQuadraticEqNegOne (Q := QuadraticForm.dualProd K W) (-f, w)
            (by simp [QuadraticForm.dualProd, hf]))
          (d, u) =
        (-d + -((f w + (f u + (-f w + -d w))) • f),
          -u + (f w + (f u + (-f w + -d w))) • w) := by
    simpa [pinIotaOfQuadraticEqNegOne, QuadraticMap.polar, QuadraticForm.dualProd,
        sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using
      pinLinearRepresentation_apply_iota_of_quadratic_eq_neg_one
      (Q := QuadraticForm.dualProd K W) (-f, w) (d, u)
      (by simp [QuadraticForm.dualProd, hf])
  have hcoef : f w + (f u + (-f w + -d w)) = f u - d w := by
    ring
  have hcoef' : -((f u - d w) : K) = d w - f u := by
    ring
  have hcoef'' : f u - d w = -((d w - f u) : K) := by
    ring
  calc
    pinLinearRepresentation (Q := QuadraticForm.dualProd K W)
        (pinIotaOfQuadraticEqNegOne (Q := QuadraticForm.dualProd K W) (-f, w)
          (by simp [QuadraticForm.dualProd, hf]))
        (d, u) =
      (-d + -((f w + (f u + (-f w + -d w))) • f),
        -u + (f w + (f u + (-f w + -d w))) • w) := hraw
    _ = (-d + -((f u - d w) • f), -u + (f u - d w) • w) := by
      simp [hcoef]
    _ = (-d + ((d w - f u) : K) • f, -u + (f u - d w) • w) := by
      have hneg : -((f u - d w) • f) = ((d w - f u) : K) • f := by
        rw [show -((f u - d w) • f) = (-(f u - d w) : K) • f by
          simpa using (neg_smul (f u - d w) f).symm]
        rw [hcoef']
      simp [hneg]
    _ = (((d w - f u) : K) • f - d, -((d w - f u) : K) • w - u) := by
      simp [hcoef'', sub_eq_add_neg, add_comm]
end Spinor
