-- Prove2me | solution 1 for YM187.my_zero_mul
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T02:28:55.490359+00:00
-- url     : https://prove2.me/submissions/dfe86da7-7e79-4ebb-a40e-11f2279d0360

theorem solution : ∀ a : Nat, 0 * a = 0
  | 0 => rfl
  | a + 1 => solution a
