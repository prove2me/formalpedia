-- Prove2me | solution 1 for YM165.thm31_polar_parallelogram_core
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T09:40:37.87269+00:00
-- url     : https://prove2.me/submissions/3c987d80-edc5-4fdc-bb7d-cc50724e00ad

theorem solution :
    Nat.beq (4 - 1) 3 = true ∧
    Nat.beq (6 - 1) 5 = true ∧
    Nat.beq (8 - 1) 7 = true ∧
    Nat.beq (3 * 3 + 1) 10 = true ∧
    Nat.beq (5 * 5 + 1) 26 = true ∧
    Nat.beq (7 * 7 + 1) 50 = true ∧
    Nat.beq (5 * 5 * 2) 50 = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
