-- Prove2me | solution 1 for LefebvreVariations.clement_twin_primes
-- status  : ACCEPTED   (prove)
-- author  : @DLamdata
-- created : 2026-11-28T00:23:04.715175+00:00
-- url     : https://prove2.me/submissions/9a13e5bb-b4c4-448b-8b12-9afef604b894

import Mathlib.NumberTheory.Wilson
import Mathlib.Tactic.Ring

theorem solution (n : ℕ) (hn : 2 ≤ n) :
    (n.Prime ∧ (n + 2).Prime) ↔ n * (n + 2) ∣ 4 * ((n - 1).factorial + 1) + n := by
  have wilson (r : ℕ) (hr : 2 ≤ r) : r.Prime ↔ r ∣ (r - 1).factorial + 1 := by
    rw [Nat.prime_iff_fac_equiv_neg_one (by omega), ← ZMod.natCast_eq_zero_iff]
    push_cast
    exact eq_neg_iff_add_eq_zero
  have hf : n.factorial = n * (n - 1).factorial := by
    simpa only [Nat.sub_add_cancel (by omega : 1 ≤ n)] using Nat.factorial_succ (n - 1)
  have shift : (n + 2 ∣ 4 * ((n - 1).factorial + 1) + n) ↔
      (n + 2 ∣ 2 * ((n + 1).factorial + 1)) := by
    have hz : (n : ZMod (n + 2)) + 2 = 0 := by
      exact_mod_cast ZMod.natCast_self (n + 2)
    have hz' : (n : ZMod (n + 2)) = -2 := eq_neg_iff_add_eq_zero.mpr hz
    rw [← ZMod.natCast_eq_zero_iff, ← ZMod.natCast_eq_zero_iff]
    rw [Nat.factorial_succ, hf]
    push_cast
    rw [hz']
    ring_nf
  have odd_of_second (hd : n + 2 ∣ 2 * ((n + 1).factorial + 1)) : Odd n := by
    rcases Nat.even_or_odd n with he | ho
    · obtain ⟨k, hk⟩ := he
      have hd' : 2 * (k + 1) ∣ 2 * ((n + 1).factorial + 1) := by
        rwa [show 2 * (k + 1) = n + 2 by omega]
      have hk₁ := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) hd'
      have hk₂ : k + 1 ∣ (n + 1).factorial := Nat.dvd_factorial (by omega) (by omega)
      have := Nat.dvd_one.mp ((Nat.dvd_add_right hk₂).mp hk₁)
      omega
    · exact ho
  have w₂ : (n + 2).Prime ↔ n + 2 ∣ (n + 1).factorial + 1 := by
    simpa only [show n + 2 - 1 = n + 1 by omega] using wilson (n + 2) (by omega)
  constructor
  · rintro ⟨hp, hq⟩
    have hd : n + 2 ∣ 2 * ((n + 1).factorial + 1) := dvd_mul_of_dvd_right (w₂.mp hq) _
    have hco : n.Coprime (n + 2) := Nat.coprime_self_add_right.mpr (odd_of_second hd).coprime_two_right
    exact hco.mul_dvd_of_dvd_of_dvd
      (dvd_add (dvd_mul_of_dvd_right ((wilson n hn).mp hp) _) (dvd_refl n)) (shift.mpr hd)
  · intro h
    have hd := shift.mp ((dvd_mul_left (n + 2) n).trans h)
    have ho := odd_of_second hd
    have hc₄ : n.Coprime 4 := ho.coprime_two_right.mul_right ho.coprime_two_right
    have hc₂ : (n + 2).Coprime 2 := by
      apply Nat.coprime_two_right.mpr
      obtain ⟨k, hk⟩ := ho
      exact ⟨k + 1, by omega⟩
    refine ⟨(wilson n hn).mpr (hc₄.dvd_of_dvd_mul_left ?_), w₂.mpr (hc₂.dvd_of_dvd_mul_left hd)⟩
    exact (Nat.dvd_add_left (dvd_refl n)).mp ((dvd_mul_right n (n + 2)).trans h)
