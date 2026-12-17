-- Prove2me | solution 1 for Sublemma.OEIS.oeis_a213243
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-17T12:56:58.641233+00:00
-- url     : https://prove2.me/submissions/43e57317-8c12-4a37-a4bd-c26c1d56cd07

import Mathlib
import Definitions.hex_30.hex_49.Def_Sublemma_Rem_oeis_a213243

set_option autoImplicit false

open Problem
open PowerSeries

/-!
Credit: @ivillar
The nonzero cubes of GF(2^n) are the image of the cube map on the cyclic unit group of order
M = 2^n - 1, so there are M/gcd(M,3) of them; the closed form, recurrence and g.f. follow.
-/

open PowerSeries Problem

theorem OMAA213243.k (n : ℕ) (hn : n ≠ 0) : 3 * (a n : ℤ) = (2 - (-1) ^ n) * (2 ^ n - 1) := by
  have h : a n = Nat.card (powMonoidHom 3 : (GaloisField 2 n)ˣ →* _).range :=
    Nat.card_congr ⟨fun x => ⟨.mk0 x.1 x.2.1, x.2.2.elim fun y hy =>
      ⟨.mk0 y (by rintro rfl; exact x.2.1 (by simp [← hy])), by ext; simp [hy]⟩⟩,
      fun u => ⟨u.1, u.1.ne_zero, u.2.elim fun v hv => ⟨v, by simp [← hv]⟩⟩,
      fun _ => rfl, fun _ => Subtype.ext (Units.ext rfl)⟩
  rw [IsCyclic.card_powMonoidHom_range, Nat.card_units, GaloisField.card 2 n hn] at h
  have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have h2 := Nat.div_mul_cancel (Nat.gcd_dvd_left (2 ^ n - 1) 3)
  rw [← h] at h2
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n <;>
  have h3 : 3 ∣ 2 ^ (2 * k) - 1 := by simpa [pow_mul] using Nat.sub_dvd_pow_sub_pow 4 1 k
  · rw [Nat.gcd_eq_right h3] at h2
    rw [Even.neg_one_pow ⟨k, two_mul k⟩]; zify [h1] at h2; linarith
  · have : ¬3 ∣ 2 ^ (2 * k + 1) - 1 := by have := @Nat.one_le_two_pow (2 * k); rw [pow_succ]; omega
    rw [Nat.Coprime.gcd_eq_one (Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 this))] at h2
    rw [Odd.neg_one_pow ⟨k, rfl⟩]; zify [h1] at h2; linarith

open OMAA213243 in
theorem solution :
    (∀ n : ℕ, 1 ≤ n → (a n : ℚ) = (-1) * ((-2 + (-1) ^ n) * (-1 + 2 ^ n)) / 3) ∧
    (∀ n : ℕ, 5 ≤ n → (a n : ℤ) = 5 * (a (n - 2) : ℤ) - 4 * (a (n - 4) : ℤ)) ∧
    PowerSeries.mk (fun n => if n = 0 then 0 else (a n : ℤ)) *
        ((X - 1) * (X + 1) * (2 * X - 1) * (2 * X + 1) : PowerSeries ℤ) =
      X * (2 * X ^ 2 + X + 1) := by
  have r (m : ℕ) : (a (m + 5) : ℤ) = 5 * a (m + 3) - 4 * a (m + 1) := by
    linarith [show 3 * ((a (m + 5) : ℤ) - 5 * a (m + 3) + 4 * a (m + 1)) = 0 by
      linear_combination k (m + 5) (by omega) - 5 * k (m + 3) (by omega) + 4 * k (m + 1) (by omega)]
  refine ⟨fun n hn => ?_, fun n hn => ?_, ?_⟩
  · have := k n (by omega); qify at this; linear_combination this / 3
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩; exact r m
  · rw [show ((X - 1) * (X + 1) * (2 * X - 1) * (2 * X + 1) : ℤ⟦X⟧) = 1 - C 5 * X ^ 2 + C 4 * X ^ 4
      by simp only [map_ofNat]; ring, show (X * (2 * X ^ 2 + X + 1) : ℤ⟦X⟧) = X ^ 3 + X ^ 3 + X ^ 2 + X
      by ring]
    ext n
    simp only [mul_add, mul_sub, mul_one, mul_left_comm _ (C _), map_add, map_sub, coeff_C_mul,
      coeff_mul_X_pow', coeff_X_pow, coeff_X, coeff_mk]
    rcases n with _|_|_|_|_|m <;> simp [add_assoc] <;>
      first | linarith [k 1 one_ne_zero, k 2 two_ne_zero, k 3 three_ne_zero, k 4 four_ne_zero] | linarith [r m]
