-- Prove2me | solution 2 for YM191Core.zero_mul_c
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T18:31:09.518816+00:00
-- url     : https://prove2.me/submissions/ec2b4f36-fb6d-493a-9107-20d8683b7aa4

theorem solution : ∀ a : Nat, 0 * a = 0
  | 0 => rfl
  | a + 1 => solution a
