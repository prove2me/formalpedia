-- Prove2me | solution 1 for YM185.nat_sq_add
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T13:48:29.671337+00:00
-- url     : https://prove2.me/submissions/8934e203-753c-4b19-9a45-406be2296781

import Definitions.hex_a0.hex_ec.Def_Core_9VDV91
import Theorems.hex_e9.hex_0d.Thm_YM185_nat_add_ac4
import Theorems.hex_b4.hex_75.Thm_YM185_nat_add_mul_c
import Theorems.hex_c3.hex_2c.Thm_YM185_nat_double

open YM185

theorem solution (a b : Nat) : (a + b) * (a + b) = (a * a + b * b) + 2 * (a * b) := by
  have h1 : (a + b) * (a + b) = (a * a + a * b) + (b * a + b * b) :=
    Eq.trans (nat_add_mul_c a b (a + b)) (Nat.mul_add a a b ▸ Nat.mul_add b a b ▸ rfl)
  have h2 : (a * a + a * b) + (b * a + b * b) = (a * a + b * b) + (a * b + b * a) :=
    Eq.trans (nat_add_ac4 (a * a) (a * b) (b * a) (b * b))
      (Eq.trans (congrArg ((a * a + b * a) + ·) (Nat.add_comm (a * b) (b * b)))
        (Eq.trans (nat_add_ac4 (a * a) (b * a) (b * b) (a * b))
          (congrArg ((a * a + b * b) + ·) (Nat.add_comm (b * a) (a * b)))))
  have h3 : a * b + b * a = 2 * (a * b) :=
    Eq.trans (congrArg (a * b + ·) (Nat.mul_comm b a)) (nat_double (a * b))
  exact Eq.trans h1 (Eq.trans h2 (congrArg ((a * a + b * b) + ·) h3))
