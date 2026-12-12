-- Prove2me | solution 1 for D4TrialityDuality.two_mul_le_sq_add_sq
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T19:14:29.291921+00:00
-- url     : https://prove2.me/submissions/756d4a5a-ec69-470f-a0d9-099266bc23f9

import Definitions.hex_0e.hex_e2.Def_D4TrialityDualityAndSymanzikDichotomy_8X7V5N

set_option maxRecDepth 200000
open D4TrialityDuality

theorem solution (a b : Nat) : 2 * a * b ≤ a * a + b * b := by
  cases Nat.le_or_ge a b with
  | inl hle =>
    let d := b - a
    have hb : b = a + d := (Nat.add_sub_of_le hle).symm
    rw [hb]
    have h1 : (a + d) * (a + d) = a * a + a * d + a * d + d * d := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm d a]
      omega
    have h2 : 2 * a * (a + d) = a * a + a * a + a * d + a * d := by
      rw [Nat.mul_add, Nat.two_mul, Nat.add_mul, Nat.add_mul]
      omega
    rw [h1, h2]
    omega
  | inr hge =>
    let d := a - b
    have ha : a = b + d := (Nat.add_sub_of_le hge).symm
    rw [ha]
    have h1 : (b + d) * (b + d) = b * b + b * d + b * d + d * d := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm d b]
      omega
    have h2 : 2 * (b + d) * b = b * b + b * b + b * d + b * d := by
      rw [Nat.mul_add, Nat.add_mul, Nat.two_mul, Nat.add_mul, Nat.two_mul, Nat.add_mul, Nat.mul_comm d b]
      omega
    rw [h1, h2]
    omega
