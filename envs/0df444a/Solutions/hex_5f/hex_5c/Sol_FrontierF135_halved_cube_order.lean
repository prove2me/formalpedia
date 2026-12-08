-- Prove2me | solution 1 for FrontierF135.halved_cube_order
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T21:27:29.584681+00:00
-- url     : https://prove2.me/submissions/c2cb63ec-bbe4-4106-816b-787e4bf854fc

theorem solution (d : Nat) (hd : 1 ≤ d) :
    2 * 2 ^ (d - 1) = 2 ^ d := by
  have h : d - 1 + 1 = d := Nat.sub_add_cancel hd
  calc
    2 * 2 ^ (d - 1) = 2 ^ (d - 1) * 2 := Nat.mul_comm 2 (2 ^ (d - 1))
    _ = 2 ^ (d - 1 + 1) := (Nat.pow_succ 2 (d - 1)).symm
    _ = 2 ^ d := congrArg (2 ^ ·) h
