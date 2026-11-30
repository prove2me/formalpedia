-- Prove2me | solution 1 for Spinor.dualProdTransvectionCliffordUnit_mul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:21:41.006133+00:00
-- url     : https://prove2.me/submissions/f185423f-a33b-4754-9d7b-aa1561be71cf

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
    dualProdTransvectionCliffordUnit (K := K) (W := W) δ w hδ *
        dualProdTransvectionCliffordUnit (K := K) (W := W) η w hη =
      dualProdTransvectionCliffordUnit (K := K) (W := W) (δ + η) w (by simpa [hδ, hη]) := by
  ext
  let Qd : QuadraticForm K (Module.Dual K W × W) := QuadraticForm.dualProd K W
  let aδ : Module.Dual K W × W := (δ, 0)
  let aη : Module.Dual K W × W := (η, 0)
  let b : Module.Dual K W × W := (0, w)
  have hb_sq : CliffordAlgebra.ι Qd b * CliffordAlgebra.ι Qd b = 0 := by
    rw [CliffordAlgebra.ι_sq_scalar]
    simp [Qd, b]
  have hcross :
      (CliffordAlgebra.ι Qd aδ * CliffordAlgebra.ι Qd b) *
          (CliffordAlgebra.ι Qd aη * CliffordAlgebra.ι Qd b) = 0 := by
    calc
      (CliffordAlgebra.ι Qd aδ * CliffordAlgebra.ι Qd b) *
          (CliffordAlgebra.ι Qd aη * CliffordAlgebra.ι Qd b) =
          CliffordAlgebra.ι Qd aδ *
            ((CliffordAlgebra.ι Qd b * CliffordAlgebra.ι Qd aη) *
              CliffordAlgebra.ι Qd b) := by
                simp [mul_assoc]
      _ = CliffordAlgebra.ι Qd aδ *
            ((-CliffordAlgebra.ι Qd aη * CliffordAlgebra.ι Qd b) *
              CliffordAlgebra.ι Qd b) := by
                rw [CliffordAlgebra.ι_mul_ι_comm (Q := Qd) b aη]
                rw [show QuadraticMap.polar Qd b aη = η w by
                  simp [QuadraticMap.polar, Qd, b, aη]]
                rw [hη]
                simp
      _ = -(CliffordAlgebra.ι Qd aδ * CliffordAlgebra.ι Qd aη) *
            (CliffordAlgebra.ι Qd b * CliffordAlgebra.ι Qd b) := by
              simp [mul_assoc]
      _ = 0 := by rw [hb_sq]; simp
  change
      (1 + CliffordAlgebra.ι Qd aδ * CliffordAlgebra.ι Qd b) *
          (1 + CliffordAlgebra.ι Qd aη * CliffordAlgebra.ι Qd b) =
        1 + CliffordAlgebra.ι Qd ((δ + η), 0) * CliffordAlgebra.ι Qd b
  simp [add_mul, mul_add, hcross, mul_assoc, add_assoc, add_left_comm, add_comm]
  have hsum :
      CliffordAlgebra.ι Qd aδ * CliffordAlgebra.ι Qd b +
          CliffordAlgebra.ι Qd aη * CliffordAlgebra.ι Qd b =
        CliffordAlgebra.ι Qd ((δ + η), 0) * CliffordAlgebra.ι Qd b := by
    rw [← add_mul]
    have hpair : aδ + aη = ((δ + η), 0) := by
      ext <;> simp [aδ, aη]
    rw [← hpair, map_add]
  exact hsum
end Spinor
