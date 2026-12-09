-- Prove2me | solution 1 for YM197.succ_add_z
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T10:53:32.25074+00:00
-- url     : https://prove2.me/submissions/e5c64dcc-d9fc-463d-9595-3e4e119b9b0f

theorem solution : (a b : Nat) -> Nat.succ a + b = Nat.succ (a + b)
  | _, 0 => rfl
  | a, Nat.succ b => congrArg Nat.succ (solution a b)
