-- Prove2me | solution 1 for YM170.thm21_factorized_cartan_core
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-08T17:17:03.988169+00:00
-- url     : https://prove2.me/submissions/2066a13b-8780-4e94-8dc8-5f0b379f8ce7

set_option autoImplicit false

theorem solution :
    Nat.beq (105 * 24 * 120) (3 * 4 * 5 * 6 * 4 * 5 * 6 * 7) = true ∧
    Nat.beq (1764 * 1) (42 * 42) = true ∧
    Nat.beq (6 * 12) (70 + 2) = true ∧
    Nat.beq (2 * 2 * (8 - 4)) (8 * 2) = true ∧
    Nat.beq (105 + 120) (15 * 15) = true ∧
    Nat.beq (1764 + 3136) (70 * 70) = true := by decide
