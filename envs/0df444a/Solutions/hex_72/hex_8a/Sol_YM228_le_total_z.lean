-- Prove2me | solution 1 for YM228.le_total_z
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T23:21:36.96235+00:00
-- url     : https://prove2.me/submissions/b171e459-e434-4559-a2e2-dc70043e4ef8

theorem solution : ∀ a b : Nat, a <= b ∨ b <= a
  | 0, _ => Or.inl (Nat.zero_le _)
  | _, 0 => Or.inr (Nat.zero_le _)
  | a + 1, b + 1 =>
    match solution a b with
    | Or.inl h => Or.inl (Nat.succ_le_succ h)
    | Or.inr h => Or.inr (Nat.succ_le_succ h)
