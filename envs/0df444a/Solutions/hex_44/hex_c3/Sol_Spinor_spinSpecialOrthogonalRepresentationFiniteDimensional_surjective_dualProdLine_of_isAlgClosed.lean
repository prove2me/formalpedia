-- Prove2me | solution 1 for Spinor.spinSpecialOrthogonalRepresentationFiniteDimensional_surjective_dualProdLine_of_isAlgClosed
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:39:13.073319+00:00
-- url     : https://prove2.me/submissions/6b173966-0057-4777-b02e-f92d8cf550d7

import Definitions.hex_c7.hex_09.Def_Spinor_ProdNeg
import Definitions.hex_45.hex_0f.Def_Spinor_OddClassification
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.CliffordAlgebra.Prod
import Definitions.hex_a8.hex_85.Def_Spinor_Covering
import Theorems.hex_94.hex_a8.Thm_Spinor_units_square_surjective_of_isAlgClosed
import Theorems.hex_a6.hex_4e.Thm_Spinor_spinSpecialOrthogonalRepresentationFiniteDimensional_surjective_dualProdLine_of_square_surjective


set_option autoImplicit false
open Spinor
universe uK uV
open scoped TensorProduct
variable {K : Type uK} [Field K] [Invertible (2 : K)]
variable {V : Type uV} [AddCommGroup V] [Module K V]
variable (Q : QuadraticForm K V)
variable [IsAlgClosed K]
namespace Spinor
theorem _root_.solution :
    Function.Surjective (spinSpecialOrthogonalRepresentationFiniteDimensional
      (Q := QuadraticForm.dualProd K K)) :=
  spinSpecialOrthogonalRepresentationFiniteDimensional_surjective_dualProdLine_of_square_surjective
    (K := K) (units_square_surjective_of_isAlgClosed (K := K))
end Spinor
