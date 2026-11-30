-- Prove2me | solution 1 for Spinor.dualProdSpecialOrthogonalOf_basisScalingLinearEquiv_two_update_mem_spin_range
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:19:40.470709+00:00
-- url     : https://prove2.me/submissions/3edb163a-f4f1-4896-a361-6f78432728f9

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
import Theorems.hex_55.hex_6f.Thm_Spinor_dualProdSpecialOrthogonalOf_basisScalingLinearEquiv_two_update_eq_transvection_four
import Theorems.hex_03.hex_c1.Thm_Spinor_dualProdSpecialOrthogonalOf_basisCoordTransvection_mem_spin_range

set_option autoImplicit false
open Spinor
universe uR uM
variable {R : Type uR} [CommRing R]
variable {M : Type uM} [AddCommGroup M] [Module R M]
variable (Q : QuadraticForm R M) [Invertible (2 : R)]
namespace Spinor
theorem _root_.solution
    {K W ι : Type*} [Field K] [AddCommGroup W] [Module K W] [Invertible (2 : K)]
    [FiniteDimensional K W] [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι K W) {i j : ι} (hij : i ≠ j) (a : Kˣ) :
    dualProdSpecialOrthogonalOfLinearEquiv (K := K)
        (basisScalingLinearEquiv (K := K) (W := W) b
          (Function.update (Function.update (fun _ => (1 : Kˣ)) i a) j a⁻¹)) ∈
      MonoidHom.range
        (spinSpecialOrthogonalRepresentationFiniteDimensional
          (Q := QuadraticForm.dualProd K W)) := by
  rw [dualProdSpecialOrthogonalOf_basisScalingLinearEquiv_two_update_eq_transvection_four
    (K := K) (W := W) (b := b) (i := i) (j := j) hij a]
  exact Subgroup.mul_mem _
    (Subgroup.mul_mem _
      (Subgroup.mul_mem _
        (dualProdSpecialOrthogonalOf_basisCoordTransvection_mem_spin_range
          (K := K) (W := W) b hij ((1 : K) - (a : K)))
        (dualProdSpecialOrthogonalOf_basisCoordTransvection_mem_spin_range
          (K := K) (W := W) b hij.symm (-1 : K)))
      (dualProdSpecialOrthogonalOf_basisCoordTransvection_mem_spin_range
        (K := K) (W := W) b hij ((1 : K) - (a : K)⁻¹)))
    (dualProdSpecialOrthogonalOf_basisCoordTransvection_mem_spin_range
      (K := K) (W := W) b hij.symm (a : K))
end Spinor
