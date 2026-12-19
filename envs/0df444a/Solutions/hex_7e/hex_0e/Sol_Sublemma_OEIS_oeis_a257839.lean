-- Prove2me | solution 1 for Sublemma.OEIS.oeis_a257839
-- status  : ACCEPTED   (disprove)
-- author  : @Brian Carpenter
-- created : 2026-12-18T19:02:34.881132+00:00
-- url     : https://prove2.me/submissions/b30ee1b6-d5a7-497f-a9f7-ae03e9659d47

import Mathlib
import Definitions.hex_35.hex_33.Def_Sublemma_Rem_oeis_a257839

set_option autoImplicit false
open Problem

-- The cube condition on prime divisors extends multiplicatively to every divisor of b².
private theorem cube_residue (m b : ℕ) (hb : 0 < b)
    (hp : ∀ p : ℕ, p.Prime → p ∣ b → p^3 ≡ 1 [MOD m])
    (d : ℕ) (hd : d ∣ b^2) : d^3 ≡ 1 [MOD m] := by
  induction d using Nat.recOnMul with
  | zero => simp [hb.ne'] at hd
  | one => simp [Nat.ModEq]
  | prime p h => exact hp p h (h.dvd_of_dvd_pow hd)
  | mul a c ha hc =>
    rw [mul_pow, ← one_mul (1 : ℕ)]
    exact (ha (dvd_trans (dvd_mul_right a c) hd)).mul (hc (dvd_trans (dvd_mul_left c a) hd))

-- Factor (m*y - b)*(m*z - b) = b². Then d = m*y - b forces m to divide 1 + b³.
private theorem exclude (m b y z : ℕ) (hb : 0 < b) (hy : 0 < y) (hz : 0 < z)
    (hp : ∀ p : ℕ, p.Prime → p ∣ b → p^3 ≡ 1 [MOD m])
    (bad : ¬ (0 : ℕ) ≡ 1 + b^3 [MOD m])
    (h : m*y*z = b*(y+z)) : False := by
  have h₁ : b ≤ m*y := by
    apply le_of_mul_le_mul_right _ hz
    nlinarith
  have h₂ : b ≤ m*z := by
    apply le_of_mul_le_mul_right _ hy
    nlinarith
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h₁
  obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le h₂
  have fac : b^2 = d*e := by
    linear_combination m*z*hd - b*hd + d*he - m*h
  have r := cube_residue m b hb hp d ⟨e, fac⟩
  have div : m ∣ d + b := ⟨y, by rw [hd, add_comm]⟩
  have sum : m ∣ d^3 + b^3 :=
    div.trans ((by decide : Odd 3).nat_add_dvd_pow_add_pow d b)
  exact bad ((Nat.modEq_zero_iff_dvd.mpr sum).symm.trans (r.add_right _))

theorem solution :
    ¬ (∀ n : ℕ, 2 < n → A257839 n = n / 4 + 1 ∨ A257839 n = n / 4 + 2) := by
  intro claim
  have hc : A257839 1129 = 283 ∨ A257839 1129 = 284 := claim 1129 (by decide)
  have hw : HasESWithX 1129 (A257839 1129) := by
    apply Nat.sInf_mem (s := {x | HasESWithX 1129 x})
    exact ⟨285, by decide, 29260, 99103620, by decide, by decide, by decide⟩
  rcases hc with h | h <;> rw [h] at hw <;> obtain ⟨_, y, z, hy, hz, eq⟩ := hw
  · refine exclude 3 (1129*283) y z (by decide) (by omega) (by omega) ?_ (by decide) ?_
    · intro p hp h
      rw [hp.dvd_mul, Nat.prime_dvd_prime_iff_eq hp (by norm_num),
        Nat.prime_dvd_prime_iff_eq hp (by norm_num)] at h
      rcases h with rfl | rfl <;> decide
    · nlinarith
  · refine exclude 7 (1129*(2*(2*71))) y z (by decide) (by omega) (by omega) ?_ (by decide) ?_
    · intro p hp h
      simp only [hp.dvd_mul, Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 1129),
        Nat.prime_dvd_prime_iff_eq hp Nat.prime_two, Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 71)] at h
      rcases h with rfl | rfl | rfl | rfl <;> decide
    · nlinarith
