-- Prove2me | solution 1 for Airr_8WZR05.ym146_universal_2wg_q7_exact_floor
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T08:12:19.423622+00:00
-- url     : https://prove2.me/submissions/20852b6d-8d57-4328-8c28-541f79284547

theorem solution :
    -- c_7 = (49 - 7 + 2)/(8*7*6) = 44/336 = 11/84
    -- Aligned Q_7^{lo}(49): 11*42*42/84 - (5*49 + 7)/2 = 231 - 126 = 105
    -- Minimum at m_*^2 = 182/11: 105^2 / 924 - (5*182 + 77)/22 = -1449/44 (cleared denom 924)
    -- Sharpening ratio 105 / (1449/44) = 220 / 69
    Nat.beq (44 * 84) (11 * 336) = true ∧
    Nat.beq (11 * 42 * 42) (84 * 231) = true ∧
    Nat.beq (231 - 126) 105 = true ∧
    Nat.beq (7 * 11 + 105) 182 = true ∧
    Nat.beq (105 * 105 + 21 * 1449) (42 * (5 * 182 + 77)) = true ∧
    Nat.beq (105 * 44 * 69) (1449 * 220) = true := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
