-- Prove2me | solution 1 for LefebvreLemmas.nt_seven_dvd_two_pow
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T07:51:47.176777+00:00
-- url     : https://prove2.me/submissions/86410a34-2d3d-43a9-96dc-b2edbe115d7a

import Mathlib

set_option autoImplicit false
theorem solution (n : ℕ) : (7 ∣ 2 ^ n - 1 ↔ 3 ∣ n) ∧ ¬ 7 ∣ 2 ^ n + 1 := by
  have ht : 2 ^ (3 * (n / 3)) ≡ 1 [MOD 7] := by
    rw [pow_mul]
    simpa using (show 2 ^ 3 ≡ 1 [MOD 7] by decide).pow (n / 3)
  have hz := ht.mul (Nat.ModEq.refl (n := 7) (2 ^ (n % 3)))
  rw [← pow_add, show 3 * (n / 3) + n % 3 = n by omega, one_mul] at hz
  change 2 ^ n % 7 = 2 ^ (n % 3) % 7 at hz
  have hp : 0 < (2 : ℕ) ^ n := by positivity
  rcases (show n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 by omega) with hr | hr | hr <;> rw [hr] at hz <;> norm_num at hz <;> omega
