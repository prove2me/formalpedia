-- Prove2me | solution 1 for Spinor.dualProdSpecialOrthogonalOfLinearEquiv_mem_spin_range_of_isAlgClosed
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:39:23.724279+00:00
-- url     : https://prove2.me/submissions/1466f30b-d170-45cc-933d-47bd11c99267

import Definitions.hex_c7.hex_09.Def_Spinor_ProdNeg
import Definitions.hex_45.hex_0f.Def_Spinor_OddClassification
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.CliffordAlgebra.Prod
import Definitions.hex_a8.hex_85.Def_Spinor_Covering
import Theorems.hex_94.hex_a8.Thm_Spinor_units_square_surjective_of_isAlgClosed
import Theorems.hex_db.hex_79.Thm_Spinor_dualProdSpecialOrthogonalOfLinearEquiv_mem_spin_range_of_square_surjective


set_option autoImplicit false
open Spinor
universe uK uV
open scoped TensorProduct
variable {K : Type uK} [Field K] [Invertible (2 : K)]
variable {V : Type uV} [AddCommGroup V] [Module K V]
variable (Q : QuadraticForm K V)
variable [IsAlgClosed K]
variable {W : Type*} [AddCommGroup W] [Module K W] [FiniteDimensional K W]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
namespace Spinor
theorem _root_.solution
    (b : Module.Basis ι K W) (i : ι) (e : W ≃ₗ[K] W) :
    dualProdSpecialOrthogonalOfLinearEquiv e ∈
      (spinSpecialOrthogonalRepresentationFiniteDimensional
        (Q := QuadraticForm.dualProd K W)).range :=
  dualProdSpecialOrthogonalOfLinearEquiv_mem_spin_range_of_square_surjective
    (K := K) (hsq := units_square_surjective_of_isAlgClosed (K := K)) b i e
end Spinor
