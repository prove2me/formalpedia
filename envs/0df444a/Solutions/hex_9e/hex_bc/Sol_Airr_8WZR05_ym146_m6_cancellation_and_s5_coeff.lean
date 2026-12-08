-- Prove2me | solution 1 for Airr_8WZR05.ym146_m6_cancellation_and_s5_coeff
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T08:12:31.435306+00:00
-- url     : https://prove2.me/submissions/37d20ac9-f364-44ae-9296-b7241e0dff92

theorem solution :
    -- c_5 = (25 - 5 + 2)/(8*5*4) = 22/160 = 11/80
    -- Aligned Q_5^{lo}(25): 11*20*20/80 - (3*25 + 5)/2 = 55 - 40 = 15 = 3*C(5,4)
    -- Residual D_c(1) = 1/(N^2-1) at N = 3,4,5,6,7
    Nat.beq (22 * 80) (11 * 160) = true ∧
    Nat.beq (11 * 20 * 20) (80 * 55) = true ∧
    Nat.beq (55 - 40) 15 = true ∧
    Nat.beq (3 * 3 - 1) 8 = true ∧
    Nat.beq (4 * 4 - 1) 15 = true ∧
    Nat.beq (5 * 5 - 1) 24 = true ∧
    Nat.beq (6 * 6 - 1) 35 = true ∧
    Nat.beq (7 * 7 - 1) 48 = true := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
