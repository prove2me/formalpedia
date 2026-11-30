-- Prove2me | solution 1 for Spinor.spinSpecialOrthogonalRepresentationFiniteDimensional_covering_dualProdLine_iff_square_surjective
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:39:02.131152+00:00
-- url     : https://prove2.me/submissions/81719389-ed74-456a-bb0f-a133777e9f7e

import Definitions.hex_c7.hex_09.Def_Spinor_ProdNeg
import Definitions.hex_45.hex_0f.Def_Spinor_OddClassification
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.CliffordAlgebra.Prod
import Definitions.hex_a8.hex_85.Def_Spinor_Covering
import Theorems.hex_31.hex_c0.Thm_Spinor_spinSpecialOrthogonalRepresentationFiniteDimensional_covering_dualProdLine_of_square_surjective
import Theorems.hex_43.hex_09.Thm_Spinor_spinSpecialOrthogonalRepresentationFiniteDimensional_surjective_dualProdLine_iff_square_surjective


set_option autoImplicit false
open Spinor
universe uK uV
open scoped TensorProduct
variable {K : Type uK} [Field K] [Invertible (2 : K)]
variable {V : Type uV} [AddCommGroup V] [Module K V]
variable (Q : QuadraticForm K V)
namespace Spinor
theorem _root_.solution :
    (Function.Surjective (spinSpecialOrthogonalRepresentationFiniteDimensional
      (Q := QuadraticForm.dualProd K K)) ∧
      ∀ x : spinGroup (QuadraticForm.dualProd K K),
        spinSpecialOrthogonalRepresentationFiniteDimensional
            (Q := QuadraticForm.dualProd K K) x = 1 ↔
          (x : CliffordAlgebra (QuadraticForm.dualProd K K)) = 1 ∨
            (x : CliffordAlgebra (QuadraticForm.dualProd K K)) = -1) ↔
      Function.Surjective (powMonoidHom (α := Kˣ) 2) := by
  constructor
  · intro hcover
    exact
      (spinSpecialOrthogonalRepresentationFiniteDimensional_surjective_dualProdLine_iff_square_surjective
        (K := K)).1 hcover.1
  · intro hsq
    exact spinSpecialOrthogonalRepresentationFiniteDimensional_covering_dualProdLine_of_square_surjective
      (K := K) hsq
end Spinor
