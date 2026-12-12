-- Prove2me | solution 1 for HarmonicFrameUncertainty.geomSum_telescoping
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T02:40:59.024047+00:00
-- url     : https://prove2.me/submissions/78344a6d-70cb-44fd-baba-ed887b146e13

import Definitions.hex_15.hex_d4.Def_HarmonicFrameUncertaintyCore_95V8TT

open HarmonicFrameUncertainty

theorem solution (a b : Nat) (hba : b ≤ a) :
    ∀ n : Nat, b ^ (n + 1) + (a - b) * geomSum a b n = a ^ (n + 1)
  | 0 => by simp [geomSum]; omega
  | n + 1 => by
    have ih := solution a b hba n
    have h1 : b ^ (n + 2) + (a - b) * (b * geomSum a b n) = b * a ^ (n + 1) := by
      calc
        b ^ (n + 2) + (a - b) * (b * geomSum a b n)
            = b * b ^ (n + 1) + b * ((a - b) * geomSum a b n) := by
              rw [Nat.pow_succ, Nat.mul_comm (b ^ (n + 1)) b,
                  ← Nat.mul_assoc, Nat.mul_comm (a - b) b, Nat.mul_assoc]
        _ = b * (b ^ (n + 1) + (a - b) * geomSum a b n) := by rw [← Nat.mul_add]
        _ = b * a ^ (n + 1) := by rw [ih]
    have h2 : b * a ^ (n + 1) + (a - b) * a ^ (n + 1) = a ^ (n + 2) := by
      rw [← Nat.add_mul, Nat.add_sub_of_le hba, Nat.pow_succ a (n + 1), Nat.mul_comm]
    change b ^ (n + 2) + (a - b) * (a ^ (n + 1) + b * geomSum a b n) = a ^ (n + 2)
    rw [Nat.mul_add]
    omega
