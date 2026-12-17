-- Prove2me | solution 1 for Nishibuchi2026.E_mul_O_ne
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T23:13:55.7109+00:00
-- url     : https://prove2.me/submissions/9a4cd979-c057-4f23-aa40-cf2a6b65b0f6

import Definitions.hex_54.hex_5f.Def_Nishibuchi2026_Defs
set_option autoImplicit false

/-!
# Nishibuchi (2026), "Infinitude of non-Wall-Sun-Sun primes": proved items

arXiv:2612.24870. Proofs written independently for this formalization.
-/

set_option autoImplicit false

open Finset Polynomial intervalIntegral

namespace Nishibuchi2026

theorem E_mul_O_ne_arch {K : Type*} [Field K] (a b x : K) (hab : b - a ≠ 0) (hab' : b + a ≠ 0)
    (h1 : x + a ≠ 0) (h2 : x - a ≠ 0) (h3 : x + b ≠ 0) (h4 : x - b ≠ 0) :
    E a 1 x * O b 1 x = (1 / (b - a) - 1 / (b + a)) * (O a 1 x - O b 1 x) := by
  simp only [E, O, pow_one]
  field_simp
  ring

end Nishibuchi2026

open Finset

set_option linter.unreachableTactic false in
set_option linter.unusedTactic false in
set_option linter.unnecessarySeqFocus false in
open Nishibuchi2026 in
theorem solution {K : Type*} [Field K] (a b x : K) (hab : b - a ≠ 0) (hab' : b + a ≠ 0)
    (h1 : x + a ≠ 0) (h2 : x - a ≠ 0) (h3 : x + b ≠ 0) (h4 : x - b ≠ 0) :
    E a 1 x * O b 1 x = (1 / (b - a) - 1 / (b + a)) * (O a 1 x - O b 1 x) := by
  apply Nishibuchi2026.E_mul_O_ne_arch <;> assumption
