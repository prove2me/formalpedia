-- Prove2me | solution 2 for UnitaryMultFiniteFree.thm08_n2_multiplicative_super_stam
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T09:15:41.96419+00:00
-- url     : https://prove2.me/submissions/f09d8184-ebad-4964-bcb8-3cf08d91fbff

theorem solution (X Y : Int) :
    2 * (X + Y + X * Y) = 2 * X + 2 * Y + 2 * (X * Y) := by
  rw [Int.mul_add, Int.mul_add]
