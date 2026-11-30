-- Prove2me | solution 1 for Spinor.spinSpecialOrthogonalPairGenerator_dualProd_line_eq_squareScaling
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:17:10.643878+00:00
-- url     : https://prove2.me/submissions/8d04e442-424e-4ceb-8ef1-1c44909ef18c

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
import Theorems.hex_fa.hex_68.Thm_Spinor_spinSpecialOrthogonalPairGenerator_apply_dualProd_line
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
    (a b : Kˣ) :
    spinSpecialOrthogonalPairGenerator (Q := QuadraticForm.dualProd K K)
        (-(((a : K)⁻¹) • (LinearMap.id : Module.Dual K K)), (a : K))
        (-(((b : K)⁻¹) • (LinearMap.id : Module.Dual K K)), (b : K))
        (by simp [QuadraticForm.dualProd])
        (by simp [QuadraticForm.dualProd]) =
      dualProdSpecialOrthogonalOfLinearEquiv (K := K) (W := K)
        (LinearEquiv.smulOfUnit ((a / b) ^ 2)) := by
  apply Subtype.ext
  apply DFunLike.ext
  intro x
  rcases x with ⟨d, u⟩
  rw [spinSpecialOrthogonalPairGenerator_apply_dualProd_line (K := K) (a := a) (b := b) (d := d)
    (u := u)]
  rw [dualProdSpecialOrthogonalOfLinearEquiv_apply_smulOfUnit (K := K) (a := (a / b) ^ 2)
    (d := d) (u := u)]
  apply Prod.ext
  · apply LinearMap.ext
    intro y
    simp [smul_eq_mul, div_eq_mul_inv, pow_two, mul_assoc, mul_comm, mul_left_comm]
  · simp [div_eq_mul_inv, pow_two, mul_assoc, mul_comm, mul_left_comm]
end Spinor
