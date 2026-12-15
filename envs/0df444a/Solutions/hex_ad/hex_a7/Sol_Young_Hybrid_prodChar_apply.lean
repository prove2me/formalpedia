-- Prove2me | solution 1 for Young.Hybrid.prodChar_apply
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:39:07.486717+00:00
-- url     : https://prove2.me/submissions/00482efb-c6f9-49af-b14f-46733f55bad3

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_f6.hex_9b.Def_Young_Hybrid_Characters
import Theorems.hex_77.hex_c7.Thm_Young_Hybrid_char_natCast_eq_zero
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

theorem solution {q p : ℕ} (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ p)
    (n : ℕ) : prodChar χ ψ n = χ n * ψ n := by
  by_cases hn : Nat.Coprime n (q * p)
  · have hc : IsCoprime (n : ℤ) ((q * p : ℕ) : ℤ) := Nat.isCoprime_iff_coprime.2 hn
    have e1 := DirichletCharacter.changeLevel_eq_cast_of_dvd' χ (dvd_mul_right q p) hc
    have e2 := DirichletCharacter.changeLevel_eq_cast_of_dvd' ψ (dvd_mul_left p q) hc
    simp only [Int.cast_natCast] at e1 e2
    rw [prodChar, MulChar.mul_apply, e1, e2]
  · rw [char_natCast_eq_zero _ hn]
    rcases Nat.coprime_mul_iff_right.not.1 hn |> not_and_or.1 with h | h
    · rw [char_natCast_eq_zero χ h, zero_mul]
    · rw [char_natCast_eq_zero ψ h, mul_zero]
