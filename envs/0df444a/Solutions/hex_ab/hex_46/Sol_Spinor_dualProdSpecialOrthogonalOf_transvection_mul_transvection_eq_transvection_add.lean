-- Prove2me | solution 1 for Spinor.dualProdSpecialOrthogonalOf_transvection_mul_transvection_eq_transvection_add
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:21:44.062171+00:00
-- url     : https://prove2.me/submissions/c8276129-8c40-4a4f-8070-704865183345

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
import Theorems.hex_8d.hex_eb.Thm_Spinor_transvection_mul_transvection_eq_transvection_add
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
    dualProdSpecialOrthogonalOfLinearEquiv (K := K)
        (LinearEquiv.transvection (f := -δ) (v := w) (by simpa using hδ)) *
      dualProdSpecialOrthogonalOfLinearEquiv (K := K)
        (LinearEquiv.transvection (f := -η) (v := w) (by simpa using hη)) =
      dualProdSpecialOrthogonalOfLinearEquiv (K := K)
        (LinearEquiv.transvection (f := -(δ + η)) (v := w) (by simpa [hδ, hη])) := by
  have h :=
    congrArg (dualProdSpecialOrthogonalOfLinearEquivHom (K := K) (W := W))
      (transvection_mul_transvection_eq_transvection_add (K := K) (W := W)
        (δ := δ) (η := η) (w := w) hδ hη)
  rw [map_mul] at h
  exact h
end Spinor
