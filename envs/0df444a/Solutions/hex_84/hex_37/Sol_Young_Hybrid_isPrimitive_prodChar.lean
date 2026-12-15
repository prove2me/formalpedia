-- Prove2me | solution 1 for Young.Hybrid.isPrimitive_prodChar
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:40:13.53264+00:00
-- url     : https://prove2.me/submissions/b638fa51-68b7-47ba-b2b6-97c1c8b2f5f7

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_f6.hex_9b.Def_Young_Hybrid_Characters
import Theorems.hex_ad.hex_a7.Thm_Young_Hybrid_prodChar_apply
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







theorem conductor_prodChar_dvd {q p : ℕ} [NeZero q] [NeZero p] (χ : DirichletCharacter ℂ q)
    (ψ : DirichletCharacter ℂ p) :
    χ.conductor ∣ (prodChar χ ψ).conductor.lcm ψ.conductor := by
  have : NeZero (q * p) := ⟨mul_ne_zero (NeZero.ne q) (NeZero.ne p)⟩
  have e : DirichletCharacter.changeLevel (dvd_mul_right q p) χ =
      prodChar χ ψ * (DirichletCharacter.changeLevel (dvd_mul_left p q) ψ)⁻¹ := by
    rw [prodChar, mul_inv_cancel_right]
  have h := DirichletCharacter.conductor_mul_dvd_lcm_conductor (prodChar χ ψ)
    (DirichletCharacter.changeLevel (dvd_mul_left p q) ψ)⁻¹
  rw [← e, DirichletCharacter.conductor_changeLevel, DirichletCharacter.conductor_inv,
    DirichletCharacter.conductor_changeLevel] at h
  exact h

theorem prodChar_comm_apply {q p : ℕ} (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ p)
    (n : ℕ) : prodChar ψ χ n = prodChar χ ψ n := by
  rw [prodChar_apply, prodChar_apply, mul_comm]













end Young.Hybrid



open Finset
open Young
open Young.Hybrid

/-- **The product of primitive characters to coprime moduli is primitive.** -/
theorem solution {q p : ℕ} [NeZero q] [NeZero p] (hqp : Nat.Coprime q p)
    {χ : DirichletCharacter ℂ q} {ψ : DirichletCharacter ℂ p} (hχ : χ.IsPrimitive)
    (hψ : ψ.IsPrimitive) : (prodChar χ ψ).IsPrimitive := by
  have : NeZero (q * p) := ⟨mul_ne_zero (NeZero.ne q) (NeZero.ne p)⟩
  set d := (prodChar χ ψ).conductor with hd
  have hdvd : d ∣ q * p := DirichletCharacter.conductor_dvd_level _
  have h1 : q ∣ d.lcm p := by
    have := conductor_prodChar_dvd χ ψ
    rwa [hχ, hψ] at this
  -- `ψ`'s side: compare with `prodChar ψ χ` at level `p * q`
  have h2 : p ∣ d := by
    have : NeZero (p * q) := ⟨mul_ne_zero (NeZero.ne p) (NeZero.ne q)⟩
    have hc := conductor_prodChar_dvd ψ χ
    rw [hχ, hψ] at hc
    -- the conductors of `prodChar ψ χ` and `prodChar χ ψ` agree
    have hsame : (prodChar ψ χ).conductor = d := by
      have e : prodChar ψ χ = DirichletCharacter.changeLevel (dvd_of_eq (mul_comm q p))
          (prodChar χ ψ) := by
        ext u
        have hu : Nat.Coprime (u : ZMod (p * q)).val (p * q) :=
          (ZMod.isUnit_iff_coprime _ _).1 (by rw [ZMod.natCast_zmod_val]; exact u.isUnit)
        have key : ∀ (Φ : DirichletCharacter ℂ (p * q)), Φ u = Φ ((u : ZMod (p * q)).val) := by
          intro Φ; rw [ZMod.natCast_zmod_val]
        rw [key, key, prodChar_comm_apply]
        have hc' : IsCoprime ((u : ZMod (p * q)).val : ℤ) ((p * q : ℕ) : ℤ) :=
          Nat.isCoprime_iff_coprime.2 hu
        have := DirichletCharacter.changeLevel_eq_cast_of_dvd' (prodChar χ ψ)
          (dvd_of_eq (mul_comm q p)) hc'
        simp only [Int.cast_natCast] at this
        rw [this]
      rw [e, DirichletCharacter.conductor_changeLevel]
    rw [hsame] at hc
    exact hqp.symm.dvd_of_dvd_mul_right (hc.trans (Nat.lcm_dvd_mul d q))
  have h1' : q ∣ d := hqp.dvd_of_dvd_mul_right (h1.trans (Nat.lcm_dvd_mul d p))
  exact Nat.dvd_antisymm hdvd (hqp.mul_dvd_of_dvd_of_dvd h1' h2)
