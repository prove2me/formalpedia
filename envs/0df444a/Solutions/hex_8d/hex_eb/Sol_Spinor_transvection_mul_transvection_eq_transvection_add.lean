-- Prove2me | solution 1 for Spinor.transvection_mul_transvection_eq_transvection_add
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:04:00.403463+00:00
-- url     : https://prove2.me/submissions/b16787c7-45bd-4cd8-8db8-5ccde82c03e9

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
variable {K : Type*} [Field K]
variable {V : Type*} [AddCommGroup V] [Module K V]
variable (Q : QuadraticForm K V) [Invertible (2 : K)] [FiniteDimensional K V]
variable {W : Type*} [AddCommGroup W] [Module K W] [FiniteDimensional K W]
omit [Invertible (2 : K)]
namespace Spinor
theorem _root_.solution
    (δ η : Module.Dual K W) (w : W) (hδ : δ w = 0) (hη : η w = 0) :
    LinearEquiv.transvection (f := -δ) (v := w) (by simpa using hδ) *
        LinearEquiv.transvection (f := -η) (v := w) (by simpa using hη) =
      LinearEquiv.transvection (f := -(δ + η)) (v := w) (by simpa [hδ, hη]) := by
  ext u
  simp [LinearMap.transvection.apply, hδ, hη, sub_eq_add_neg, add_smul,
    add_assoc, add_left_comm, add_comm]
end Spinor
