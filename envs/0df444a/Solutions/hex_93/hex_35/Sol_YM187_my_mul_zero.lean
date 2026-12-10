-- Prove2me | solution 1 for YM187.my_mul_zero
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T02:28:44.021659+00:00
-- url     : https://prove2.me/submissions/8c47dc36-ec9b-4138-9177-44a8af9314ef

theorem solution : ∀ a : Nat, a * 0 = 0
  | 0 => rfl
  | _ + 1 => rfl
