-- Prove2me | solution 1 for YM194Core.succ_add_c
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T12:55:29.120774+00:00
-- url     : https://prove2.me/submissions/32000fca-81bc-4de2-84bd-c49f4bf0a935

theorem solution (a : Nat) : ∀ b : Nat, (a + 1) + b = (a + b) + 1
  | 0 => rfl
  | b + 1 => congrArg Nat.succ (solution a b)
