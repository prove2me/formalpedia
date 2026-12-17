-- Prove2me | solution 1 for Nishibuchi2026.jacobi_five
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T23:20:18.790811+00:00
-- url     : https://prove2.me/submissions/a78dd103-a143-4479-9b4f-782228f49200

import Definitions.hex_54.hex_5f.Def_Nishibuchi2026_Defs
set_option autoImplicit false

/-!
# Nishibuchi (2026), "Infinitude of non-Wall-Sun-Sun primes": proved items

arXiv:2612.24870. Proofs written independently for this formalization.
-/

set_option autoImplicit false

open Finset Polynomial intervalIntegral

namespace Nishibuchi2026

instance fact_prime_five : Fact (Nat.Prime 5) := ⟨by norm_num⟩

theorem jacobi_five_arch (p : ℕ) : jacobiSym (p : ℤ) 5 =
    if p % 5 = 0 then 0 else if p % 5 = 1 ∨ p % 5 = 4 then 1 else -1 := by
  rw [jacobiSym.mod_left]
  have h : ((p : ℤ) % ((5 : ℕ) : ℤ)) = ((p % 5 : ℕ) : ℤ) := by push_cast; rfl
  rw [h]
  have hlt : p % 5 < 5 := Nat.mod_lt _ (by norm_num)
  generalize p % 5 = r at hlt ⊢
  interval_cases r <;>
    (rw [← jacobiSym.legendreSym.to_jacobiSym]; unfold legendreSym; rw [quadraticChar_apply]
     unfold quadraticCharFun; decide)

end Nishibuchi2026

open Finset

set_option linter.unreachableTactic false in
set_option linter.unusedTactic false in
set_option linter.unnecessarySeqFocus false in
open Nishibuchi2026 in
theorem solution (p : ℕ) : jacobiSym (p : ℤ) 5 =
    if p % 5 = 0 then 0 else if p % 5 = 1 ∨ p % 5 = 4 then 1 else -1 := by
  apply Nishibuchi2026.jacobi_five_arch <;> assumption
