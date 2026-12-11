-- Prove2me | solution 1 for MimoFirCalibration.theorem21_envelope_inequalities
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-11T20:59:18.858987+00:00
-- url     : https://prove2.me/submissions/d264362f-3228-4fd7-a83c-9d746c04e4ac

import Definitions.hex_8e.hex_49.Def_MimoFirCalibration_82XVWG

open MimoFirCalibration
theorem solution :
    -- 216*e/25 < 24 (using e < 27182819/10^7), 24^3 < 2^14, 3^9 < 2^15
    (216 * 27182819 < 24 * 25 * 10000000) ∧
    (24 ^ 3 < 2 ^ 14) ∧
    (3 ^ 9 < 2 ^ 15) ∧
    -- 4*e < 11, (8+sqrt(63))/(3+sqrt(8)) < 11/4 (via 2.828^2 < 8 and 16*4*1000 < 11*5828)
    (4 * 27182819 < 11 * 10000000) ∧
    (2828 * 2828 < 8 * 1000 * 1000) ∧
    (16 * 4 * 1000 < 11 * 5828) ∧
    -- (1331/16)^2 < 2^13 and 11^5 < 2^3 * 32^3
    (1331 * 1331 < 16 * 16 * 8192) ∧
    (11 ^ 5 < 8 * 32 ^ 3) ∧
    -- Lemma 2.4 base N=7 and monotone step: 108 * 11^6 <= 2^63 and 12^6 < 512 * 11^6
    (108 * 11 ^ 6 ≤ 2 ^ 63) ∧
    (12 ^ 6 < 512 * 11 ^ 6) ∧
    -- Lemma 2.5 Neumann & correction exponents at N=7: 122 - 53*7 <= -9 and -61*7 + 370 = -57 < 0
    (122 + 9 ≤ 53 * 7) ∧
    (370 < 61 * 7) ∧
    -- Proposition 2.7 Chernoff rate > 1/39 > 2/81
    (39 * 2 < 81 * 1) := by
  first
    | decide
    | (intros; omega)
    | (simp only []; decide)
    | (intro y; simp only []; decide)
    | (refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide)
    | (simp only []; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide)
    | (intro p k h; induction p generalizing k with
        | nil => cases k <;> rfl
        | cons a t ih => cases k with
          | zero => simp at h
          | succ k => simp [qPolyCoeffAt] at *; exact ih k (by omega))
    | (simp only []; refine ⟨?_, ?_, ?_⟩ <;> omega)
    | grind
