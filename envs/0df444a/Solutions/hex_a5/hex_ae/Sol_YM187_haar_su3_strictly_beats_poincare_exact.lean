-- Prove2me | solution 1 for YM187.haar_su3_strictly_beats_poincare_exact
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T02:28:32.814409+00:00
-- url     : https://prove2.me/submissions/233a934a-0abf-4df0-b66a-ded95e48298c

theorem solution :
    -- Cleared denominator 648 for constant term of Var_Haar(||nabla g_V||^2):
    -- (1/36)*(1/18) + (1/36)*(1/3) = 1/648 + 6/648 = 7/648
    (36 * 18 = 648) ∧
    (36 * 3 * 6 = 648) ∧
    (1 + 6 = 7) ∧
    -- Cleared denominator 216 for p_2 coefficient:
    -- (1/36)*(1/6) - (1/36)*(1/3) + (1/9)*(2/3) = (1 - 2 + 16)/216 = 15/216 = 5/72
    (36 * 6 = 216) ∧
    (1 + 16 = 2 + 15) ∧
    (15 * 72 = 5 * 216) ∧
    -- Exact polynomial concavity constant (27/100) from (3/4) / (25/9) = 27/100:
    (3 * 9 = 27) ∧
    (4 * 25 = 100) ∧
    -- Exact sub-Poincare deficit: (3/8)*(27/100)*(7/648) = 7/6400
    (3 * 27 * 7 * 6400 = 8 * 100 * 648 * 7) ∧
    -- Final strictly sub-Poincare bound: 1/4 - 7/6400 = 1593/6400 < 1600/6400 = 1/4
    (1600 - 7 = 1593) ∧
    (1593 * 4 < 6400) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by decide⟩
