-- Prove2me | solution 2 for YM170.thm21_factorized_cartan_core
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T17:50:00.87602+00:00
-- url     : https://prove2.me/submissions/7606e9a7-841c-4187-b81b-38c640f5b1ca

theorem solution :
    Nat.beq (105 * 24 * 120) (3 * 4 * 5 * 6 * 4 * 5 * 6 * 7) = true ∧
    Nat.beq (1764 * 1) (42 * 42) = true ∧
    Nat.beq (6 * 12) (70 + 2) = true ∧
    Nat.beq (2 * 2 * (8 - 4)) (8 * 2) = true ∧
    Nat.beq (105 + 120) (15 * 15) = true ∧
    Nat.beq (1764 + 3136) (70 * 70) = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
