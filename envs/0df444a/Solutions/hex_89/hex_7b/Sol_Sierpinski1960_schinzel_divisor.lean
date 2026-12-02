-- Prove2me | solution 1 for Sierpinski1960.schinzel_divisor
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-01T10:15:19.560178+00:00
-- url     : https://prove2.me/submissions/d6bb6b1e-b11c-4b1f-85ee-d8ee7871ff16

import Mathlib.NumberTheory.Fermat
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.NormNum.Prime

import Mathlib.FieldTheory.Finite.Basic

open Nat

theorem solution (k P : ℕ) (_hk : 0 < k) (hP : Odd P)
    (hcov : ∀ n : ℕ, 1 ≤ n → ∃ p : ℕ, p.Prime ∧ p ∣ P ∧ p ∣ 2 ^ n + k) :
    ∀ n : ℕ, 1 ≤ n → ∃ p : ℕ, p.Prime ∧ p ∣ P ∧ p ∣ k * 2 ^ n + 1 := by
  intro n hn
  have hP0 : 0 < P := hP.pos
  obtain ⟨p₁, hp₁, hp₁P, -⟩ := hcov 1 le_rfl
  have hP2 : 2 ≤ P := le_trans hp₁.two_le (Nat.le_of_dvd hP0 hp₁P)
  have htot : 2 ≤ P.totient := by
    have h0 : 0 < P.totient := Nat.totient_pos.2 hP0
    have h1 : P.totient ≠ 1 := by
      rw [Ne, Nat.totient_eq_one_iff]
      rintro (h | h)
      · omega
      · rw [h] at hP; exact absurd hP (by decide)
    omega
  set m := n * (P.totient - 1) with hm
  have hm1 : 1 ≤ m := by
    have : 1 ≤ P.totient - 1 := by omega
    exact Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
  obtain ⟨p, hp, hpP, hpd⟩ := hcov m hm1
  refine ⟨p, hp, hpP, ?_⟩
  have hcop : Nat.Coprime 2 P := (Nat.coprime_two_left).2 hP
  have hEuler : 2 ^ (n * P.totient) ≡ 1 [MOD p] := by
    have h := (Nat.ModEq.pow_totient hcop).of_dvd hpP
    have h' := h.pow n
    rw [one_pow, ← pow_mul, mul_comm] at h'
    exact h'
  have hsum : n + m = n * P.totient := by
    have h := Nat.sub_add_cancel (show 1 ≤ P.totient by omega)
    calc n + m = n * ((P.totient - 1) + 1) := by rw [hm]; ring
      _ = n * P.totient := by rw [h]
  have h0 : 2 ^ (n * P.totient) + k * 2 ^ n ≡ 0 [MOD p] := by
    apply Nat.modEq_zero_iff_dvd.2
    have e : 2 ^ (n * P.totient) + k * 2 ^ n = 2 ^ n * (2 ^ m + k) := by
      rw [← hsum, pow_add]; ring
    rw [e]
    exact dvd_mul_of_dvd_right hpd _
  have h1 : 1 + k * 2 ^ n ≡ 0 [MOD p] := ((hEuler.add_right (k * 2 ^ n)).symm).trans h0
  rw [add_comm] at h1
  exact Nat.modEq_zero_iff_dvd.1 h1
