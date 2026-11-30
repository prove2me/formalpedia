-- Prove2me | solution 1 for Spinor.basisTransvectionCliffordUnit_conjAct_eq_basisTransvectionLinearEquiv
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:04:25.171763+00:00
-- url     : https://prove2.me/submissions/9a55b456-ecb9-42c1-99c5-bc19214d1542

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
import Theorems.hex_51.hex_21.Thm_Spinor_dualProdTransvectionCliffordUnit_conjAct_eq_transvection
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
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
omit [Invertible (2 : K)]
namespace Spinor
theorem _root_.solution
    (b : Module.Basis ι K W) (t : Matrix.TransvectionStruct ι K)
    (d : Module.Dual K W) (u : W) :
    ConjAct.toConjAct (basisTransvectionCliffordUnit (K := K) (W := W) b t) •
        CliffordAlgebra.ι (QuadraticForm.dualProd K W) (d, u) =
      CliffordAlgebra.ι (QuadraticForm.dualProd K W)
        (((dualProdSpecialOrthogonalOfLinearEquiv (K := K)
            (basisTransvectionLinearEquiv (K := K) (W := W) b t)).1) (d, u)) := by
  unfold basisTransvectionCliffordUnit
  simpa [basisTransvectionLinearEquiv] using
    (dualProdTransvectionCliffordUnit_conjAct_eq_transvection (K := K) (W := W)
      (-((t.c : K) • b.coord t.j)) (b t.i) (by simp [Module.Basis.coord_apply, t.hij]) d u)
end Spinor
