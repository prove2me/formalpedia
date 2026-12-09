-- Prove2me | solution 1 for YM197.zero_mul_z
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T10:54:16.811909+00:00
-- url     : https://prove2.me/submissions/5891795b-cb8e-455f-8d3c-df8ea5134657

theorem solution : (a : Nat) -> 0 * a = 0
  | 0 => rfl
  | Nat.succ n => solution n
