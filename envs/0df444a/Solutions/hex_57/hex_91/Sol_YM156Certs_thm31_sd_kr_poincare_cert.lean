-- Prove2me | solution 1 for YM156Certs.thm31_sd_kr_poincare_cert
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T17:00:29.800237+00:00
-- url     : https://prove2.me/submissions/0edfe263-c562-412e-a73c-c5988b5fa862

theorem solution :
    Nat.beq (2 * 2 * 2 * 4) (1 * 3 * 3 * 3 + 5) = true ∧
    Nat.beq (3 * 3 * 3 * 5) (2 * 4 * 4 * 4 + 7) = true ∧
    Nat.beq (4 * 4 * 4 * 6) (3 * 5 * 5 * 5 + 9) = true ∧
    Nat.beq (5 * 5 * 5 * 7) (4 * 6 * 6 * 6 + 11) = true ∧
    Nat.beq (3 * 5 + 1) (4 * 4) = true := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩
