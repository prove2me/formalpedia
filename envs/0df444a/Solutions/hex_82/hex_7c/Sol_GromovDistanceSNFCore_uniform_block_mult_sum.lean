-- Prove2me | solution 1 for GromovDistanceSNFCore.uniform_block_mult_sum
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T02:07:09.628168+00:00
-- url     : https://prove2.me/submissions/5d6ca7fe-ff04-4278-9f4b-e019f9eca636

theorem solution (r b : Nat) (hr : 2 <= r) (hb : 2 <= b) :
    (b * (r - 2) + 2) + (b - 2) + 1 = 1 + b * (r - 1) := by
  have h1 : b * (r - 2) + b = b * (r - 1) := by
    calc
      b * (r - 2) + b = b * (r - 2) + b * 1 := by rw [Nat.mul_one]
      _ = b * ((r - 2) + 1) := by rw [← Nat.mul_add]
      _ = b * (r - 1) := by
          have : (r - 2) + 1 = r - 1 := by omega
          rw [this]
  omega
