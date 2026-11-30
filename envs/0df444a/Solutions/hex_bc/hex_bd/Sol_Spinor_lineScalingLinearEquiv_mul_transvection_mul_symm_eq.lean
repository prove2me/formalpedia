-- Prove2me | solution 1 for Spinor.lineScalingLinearEquiv_mul_transvection_mul_symm_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:04:03.151024+00:00
-- url     : https://prove2.me/submissions/9bed09ea-3ca6-48ce-bbd3-7e7b3a6d2903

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
    (f : Module.Dual K W) (w : W) (hf : f w = 1) (t : Kˣ)
    (δ : Module.Dual K W) (hδ : δ w = 0) :
    lineScalingLinearEquiv (f := f) (w := w) hf t *
        LinearEquiv.transvection (f := -δ) (v := w) (by simpa using hδ) *
        (lineScalingLinearEquiv (f := f) (w := w) hf t).symm =
      LinearEquiv.transvection (f := -(((t : K) • δ))) (v := w)
        (by simpa [smul_eq_mul] using hδ) := by
  ext u
  let e := lineScalingLinearEquiv (f := f) (w := w) hf t
  change e ((LinearEquiv.transvection (f := -δ) (v := w) (by simpa using hδ)) (e.symm u)) =
    LinearEquiv.transvection (f := -(((t : K) • δ))) (v := w)
      (by simpa [smul_eq_mul] using hδ) u
  have hδe : δ (e.symm u) = δ u := by
    rw [lineScalingLinearEquiv_symm_apply]
    simp [hδ]
  have hew : e w = (t : K) • w := by
    rw [lineScalingLinearEquiv_apply]
    calc
      w + ((((t : K) - 1) * f w) : K) • w = w + (((t : K) - 1) : K) • w := by
        rw [hf, mul_one]
      _ = (((1 : K) + ((t : K) - 1)) : K) • w := by
        rw [add_smul, one_smul]
      _ = (t : K) • w := by simp
  calc
    e ((LinearEquiv.transvection (f := -δ) (v := w) (by simpa using hδ)) (e.symm u)) =
      e (e.symm u - (δ (e.symm u) : K) • w) := by
        simp [LinearMap.transvection.apply, sub_eq_add_neg]
    _ = e (e.symm u) - (δ (e.symm u) : K) • e w := by
        simp [map_sub, map_smul]
    _ = u - (δ u : K) • ((t : K) • w) := by rw [e.apply_symm_apply, hδe, hew]
    _ = u - (((t : K) * δ u) : K) • w := by
        simp [smul_smul, mul_assoc, mul_left_comm, mul_comm]
    _ = LinearEquiv.transvection (f := -(((t : K) • δ))) (v := w)
          (by simpa [smul_eq_mul] using hδ) u := by
        simp [LinearMap.transvection.apply, sub_eq_add_neg, smul_eq_mul, mul_assoc, mul_comm]
end Spinor
