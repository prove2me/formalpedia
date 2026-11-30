-- Prove2me | solution 1 for numericalRadius_commutator_le_eight_mul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T15:45:34.291473+00:00
-- url     : https://prove2.me/submissions/de54fe72-4658-49cb-a1fc-12d418e5ca90

import Mathlib.Analysis.Normed.Operator.Mul
import Definitions.hex_a2.hex_0f.Def_Operator_NumericalRange_Radius
import Definitions.hex_6f.hex_b0.Def_Operator_NumericalRange_RadiusAlgebra
import Theorems.hex_bf.hex_0b.Thm_numericalRadius_mul_le_four_mul
import Theorems.hex_65.hex_5a.Thm_numericalRadius_sub_le


set_option autoImplicit false
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
theorem _root_.solution
    (A B : E →L[ℂ] E) :
    numericalRadius (A * B - B * A) ≤
      8 * numericalRadius A * numericalRadius B := by
  calc
    numericalRadius (A * B - B * A) ≤
        numericalRadius (A * B) + numericalRadius (B * A) :=
      numericalRadius_sub_le (A * B) (B * A)
    _ ≤ 4 * numericalRadius A * numericalRadius B +
        4 * numericalRadius B * numericalRadius A :=
      add_le_add (numericalRadius_mul_le_four_mul A B)
        (numericalRadius_mul_le_four_mul B A)
    _ = 8 * numericalRadius A * numericalRadius B := by ring
