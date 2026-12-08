-- Prove2me | solution 1 for YM202.thm5_casimir_spectral_gap_su4_to_su11
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-08T15:12:33.410596+00:00
-- url     : https://prove2.me/submissions/11e214a4-32e5-42fc-b846-fd526cc755d7


theorem solution :
    (4 * 4 - 1) < 2 * 5 * 2 ∧
    (5 * 5 - 1) < 2 * 6 * 3 ∧
    (6 * 6 - 1) < 2 * 7 * 4 ∧
    (7 * 7 - 1) < 2 * 8 * 5 ∧
    (8 * 8 - 1) < 2 * 9 * 6 ∧
    (9 * 9 - 1) < 2 * 10 * 7 ∧
    (10 * 10 - 1) < 2 * 11 * 8 ∧
    (11 * 11 - 1) < 2 * 12 * 9 := by
  first
  | omega
  | decide
  | grind
  | (exact Nat.mul_le_mul_left _ h)
  | (exact Nat.mul_le_mul_right _ h)
