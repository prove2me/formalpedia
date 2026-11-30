-- Prove2me | solution 1 for Spinor.dualProdTransvectionCliffordUnit_conjAct_eq_transvection
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:02:28.252379+00:00
-- url     : https://prove2.me/submissions/7a07a914-c16b-4306-9b6b-1b5c7430be70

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
import Theorems.hex_e0.hex_29.Thm_P2M_Spinor_dualProdTransvectionCliffordUnit_conjAct___eb16cf681773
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
    (δ : Module.Dual K W) (w : W) (hδ : δ w = 0)
    (d : Module.Dual K W) (u : W) :
    ConjAct.toConjAct
        (dualProdTransvectionCliffordUnit (K := K) (W := W) δ w hδ) •
          CliffordAlgebra.ι (QuadraticForm.dualProd K W) (d, u) =
      CliffordAlgebra.ι (QuadraticForm.dualProd K W)
        (((dualProdSpecialOrthogonalOfLinearEquiv (K := K)
            (LinearEquiv.transvection (f := -δ) (v := w) (by simpa using hδ))).1) (d, u)) := by
  rw [dualProdTransvectionCliffordUnit_conjAct_ι,
    dualProdSpecialOrthogonalOfLinearEquiv_apply_transvection (K := K) (W := W)
      (δ := δ) (w := w) hδ]
end Spinor
