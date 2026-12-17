-- Prove2me | solution 1 for Nishibuchi2026.E_mul_O_eq
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T23:14:34.520655+00:00
-- url     : https://prove2.me/submissions/e7f34934-c8fb-416f-acad-3810edcc3b45

import Definitions.hex_54.hex_5f.Def_Nishibuchi2026_Defs
set_option autoImplicit false

/-!
# Nishibuchi (2026), "Infinitude of non-Wall-Sun-Sun primes": proved items

arXiv:2612.24870. Proofs written independently for this formalization.
-/

set_option autoImplicit false

open Finset Polynomial intervalIntegral

namespace Nishibuchi2026

theorem E_mul_O_eq_arch {K : Type*} [Field K] (a x : K) :
    E a 1 x * O a 1 x = O a 2 x := by
  simp only [E, O, div_eq_mul_inv, one_mul, pow_one, ← inv_pow]
  ring

end Nishibuchi2026

open Finset

set_option linter.unreachableTactic false in
set_option linter.unusedTactic false in
set_option linter.unnecessarySeqFocus false in
open Nishibuchi2026 in
theorem solution {K : Type*} [Field K] (a x : K) :
    E a 1 x * O a 1 x = O a 2 x := by
  apply Nishibuchi2026.E_mul_O_eq_arch <;> assumption
