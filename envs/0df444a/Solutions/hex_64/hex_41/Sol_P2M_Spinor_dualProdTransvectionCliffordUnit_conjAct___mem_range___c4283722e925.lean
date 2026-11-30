-- Prove2me | solution 1 for P2M_Spinor_dualProdTransvectionCliffordUnit_conjAct___mem_range___c4283722e925
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:21:31.631929+00:00
-- url     : https://prove2.me/submissions/eb9f78b8-c457-4cab-8616-691894e44115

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
          CliffordAlgebra.ι (QuadraticForm.dualProd K W) (d, u) ∈
        LinearMap.range (CliffordAlgebra.ι (QuadraticForm.dualProd K W)) := by
  rw [dualProdTransvectionCliffordUnit_conjAct_ι]
  exact LinearMap.mem_range_self _ _
end Spinor
