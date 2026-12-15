-- Prove2me | solution 1 for Young.Hybrid.char_natCast_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:38:03.158197+00:00
-- url     : https://prove2.me/submissions/1be8f028-3cef-4387-a0f7-69fc3a3b3c0c

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_f6.hex_9b.Def_Young_Hybrid_Characters
import Mathlib

/-!
# Products of primitive characters to coprime moduli

For `χ` primitive mod `q` and `ψ` primitive mod `p` with `(q, p) = 1`, the character
`prodChar χ ψ` mod `qp` takes the values `χ(n) ψ(n)`, is primitive (`isPrimitive_prodChar`),
and determines `χ` and `ψ` (`prodChar_injective_left`).  Also: there are at least `p - 2`
primitive characters mod a prime `p` (`card_primitive_prime_ge`).
-/

open Finset

namespace Young.Hybrid























end Young.Hybrid



open Finset
open Young
open Young.Hybrid

theorem solution {q : ℕ} (χ : DirichletCharacter ℂ q) {n : ℕ}
    (h : ¬ Nat.Coprime n q) : χ n = 0 :=
  MulChar.map_nonunit χ (fun hu ↦ h ((ZMod.isUnit_iff_coprime n q).1 hu))
