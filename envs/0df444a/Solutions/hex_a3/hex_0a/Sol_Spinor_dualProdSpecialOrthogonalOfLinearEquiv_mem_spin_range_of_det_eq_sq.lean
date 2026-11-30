-- Prove2me | solution 1 for Spinor.dualProdSpecialOrthogonalOfLinearEquiv_mem_spin_range_of_det_eq_sq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:20:53.485624+00:00
-- url     : https://prove2.me/submissions/d369f116-6b42-4e88-b46f-2122170ba89a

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
import Theorems.hex_f5.hex_14.Thm_Spinor_dualProdSpecialOrthogonalOfLinearEquiv_eq_list_basisTransvection_mul_basisScalingLinearEquiv_mul_list_basisTransvection_of_det_eq_sq
import Theorems.hex_c1.hex_fc.Thm_Spinor_dualProdSpecialOrthogonalOf_list_basisTransvectionLinearEquiv_prod_mem_spin_range
import Theorems.hex_dc.hex_24.Thm_Spinor_dualProdSpecialOrthogonalOf_basisScalingLinearEquiv_mem_spin_range_of_prod_eq_sq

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
    (b : Module.Basis ι K W) (i : ι) (e : W ≃ₗ[K] W) (u : Kˣ)
    (hdet : LinearEquiv.det e = u ^ 2) :
    dualProdSpecialOrthogonalOfLinearEquiv (K := K) e ∈
      MonoidHom.range
        (spinSpecialOrthogonalRepresentationFiniteDimensional
          (Q := QuadraticForm.dualProd K W)) := by
  rcases
      dualProdSpecialOrthogonalOfLinearEquiv_eq_list_basisTransvection_mul_basisScalingLinearEquiv_mul_list_basisTransvection_of_det_eq_sq
        (K := K) (W := W) (b := b) (e := e) (u := u) hdet with
    ⟨L, L', t, htprod, he⟩
  rw [he]
  exact Subgroup.mul_mem _
    (Subgroup.mul_mem _
      (dualProdSpecialOrthogonalOf_list_basisTransvectionLinearEquiv_prod_mem_spin_range
        (K := K) (W := W) b L)
      (dualProdSpecialOrthogonalOf_basisScalingLinearEquiv_mem_spin_range_of_prod_eq_sq
        (K := K) (W := W) b i t u htprod))
    (dualProdSpecialOrthogonalOf_list_basisTransvectionLinearEquiv_prod_mem_spin_range
      (K := K) (W := W) b L')
end Spinor
