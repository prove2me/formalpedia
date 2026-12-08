-- Prove2me | solution 1 for CasimirFarkasImpossibilityCerts.universal_farkas_strict_gap
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T14:08:10.456292+00:00
-- url     : https://prove2.me/submissions/7f96b7d0-b978-4396-80e1-256db0779ed8

theorem solution :
    (Nat.blt (2 * 2) 5 = true) ∧
    (Nat.blt 1 7 = true) ∧
    (11 - 4 = 7) ∧
    (4 * 1 + 1 * 4 = 8) ∧
    (1 * 11 = 11) ∧
    (11 * 1 = 1 * 11) := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
