-- Prove2me | solution 1 for YM169.thm41_fricke_vogt_16cell_core
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T04:42:13.188536+00:00
-- url     : https://prove2.me/submissions/7681002c-19b3-403b-b252-a59f29097188

theorem solution :
    Nat.beq (16 / 8) 2 = true ∧
    Nat.beq (16 * 4 - 4 * (4 + 4 + 1 - 2)) (9 * 4) = true ∧
    Nat.beq (16 * 16 - 4 * (16 + 16 + 1 + 4)) (27 * 4) = true ∧
    Nat.beq (8 * 3) 24 = true ∧
    Nat.beq (3 * 3) 9 = true :=
  And.intro rfl (And.intro rfl (And.intro rfl (And.intro rfl rfl)))
