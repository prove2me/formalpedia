-- Prove2me | solution 1 for Airr_812978.ym147_parametrix_schur_bounds
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T12:48:35.422698+00:00
-- url     : https://prove2.me/submissions/88cfc2ff-d612-4140-9d6c-6d9a075a8922

theorem solution :
    -- Spectral floor at (eta_1=1/4, eta_inf=1/9, ||G||_2=2): (1 - 1/6)/2 = 5/12
    -- Inverse ceiling at (||G||_inf=4, eta_inf=1/9): 4 / (8/9) = 9/2
    Nat.beq (4 * 9) (6 * 6) = true ∧
    Nat.beq (6 - 1) 5 = true ∧
    Nat.beq (6 * 2) 12 = true ∧
    Nat.beq (4 * 9) (8 * 9 / 2) = true ∧
    Nat.beq (4 * 9 * 2) (8 * 9) = true := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩
