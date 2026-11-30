-- Prove2me | solution 1 for ClassNumberFormula.absNorm_mul_eq_of_coprime_norms
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-11-28T12:15:46.678909+00:00
-- url     : https://prove2.me/submissions/84467ed1-75b9-4aa8-823d-ec4700f2c6ec

import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Definitions.hex_9b.hex_14.Def_ClassNumberFormula_Kronecker

set_option autoImplicit false

open NumberField

theorem solution (K : Type*) [Field K] [NumberField K]
    (I J : Ideal (𝓞 K)) :
    Ideal.absNorm (I * J) = Ideal.absNorm I * Ideal.absNorm J :=
  map_mul Ideal.absNorm I J
