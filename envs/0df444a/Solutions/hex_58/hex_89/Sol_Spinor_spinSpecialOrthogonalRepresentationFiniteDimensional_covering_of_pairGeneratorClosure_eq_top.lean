-- Prove2me | solution 1 for Spinor.spinSpecialOrthogonalRepresentationFiniteDimensional_covering_of_pairGeneratorClosure_eq_top
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:37:25.786195+00:00
-- url     : https://prove2.me/submissions/0a700ebd-657d-4b72-b343-145121804928

import Definitions.hex_c7.hex_09.Def_Spinor_ProdNeg
import Definitions.hex_45.hex_0f.Def_Spinor_OddClassification
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.CliffordAlgebra.Prod
import Definitions.hex_a8.hex_85.Def_Spinor_Covering
import Theorems.hex_ba.hex_a7.Thm_Spinor_spinSpecialOrthogonalRepresentationFiniteDimensional_eq_one_iff_coe_eq_one_or_neg_one
import Theorems.hex_87.hex_b7.Thm_Spinor_spinSpecialOrthogonalRepresentationFiniteDimensional_surjective_of_pairGeneratorClosure_eq_top


set_option autoImplicit false
open Spinor
universe uK uV
open scoped TensorProduct
variable {K : Type uK} [Field K] [Invertible (2 : K)]
variable {V : Type uV} [AddCommGroup V] [Module K V]
variable (Q : QuadraticForm K V)
namespace Spinor
theorem _root_.solution
    [FiniteDimensional K V] (hQ : Q.Nondegenerate)
    (hgen : Subgroup.closure (spinSpecialOrthogonalPairGeneratorSet (Q := Q)) = ⊤) :
    Function.Surjective (spinSpecialOrthogonalRepresentationFiniteDimensional (Q := Q)) ∧
      ∀ x : spinGroup Q,
        spinSpecialOrthogonalRepresentationFiniteDimensional (Q := Q) x = 1 ↔
          (x : CliffordAlgebra Q) = 1 ∨ (x : CliffordAlgebra Q) = -1 := by
  constructor
  · exact spinSpecialOrthogonalRepresentationFiniteDimensional_surjective_of_pairGeneratorClosure_eq_top
      (Q := Q) hgen
  · intro x
    exact spinSpecialOrthogonalRepresentationFiniteDimensional_eq_one_iff_coe_eq_one_or_neg_one
      (Q := Q) hQ x
end Spinor
