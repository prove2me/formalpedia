-- Prove2me | solution 1 for ClassNumberFormula.absNorm_mul
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-11-29T19:19:15.214204+00:00
-- url     : https://prove2.me/submissions/1838ecd1-f999-4750-8396-50cfb8b1ea9f

import Mathlib
import Definitions.hex_9b.hex_14.Def_ClassNumberFormula_Kronecker

open NumberField

theorem solution (K : Type*) [Field K] [NumberField K] (I J : Ideal (𝓞 K)) :
    Ideal.absNorm (I * J) = Ideal.absNorm I * Ideal.absNorm J :=
  map_mul Ideal.absNorm I J
