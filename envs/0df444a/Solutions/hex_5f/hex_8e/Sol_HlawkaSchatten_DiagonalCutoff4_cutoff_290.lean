-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.cutoff_290
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-17T16:21:35.7123+00:00
-- url     : https://prove2.me/submissions/2ae2ab24-a46c-4ff4-9c5f-389b03913df8

import Theorems.hex_06.hex_ef.Thm_HlawkaSchatten_DiagonalCutoff4_cutoff_300
import Theorems.hex_6f.hex_78.Thm_HlawkaSchatten_DiagonalCutoff21_complex_least_of_real_three
import Theorems.hex_f0.hex_e2.Thm_Hlawka290_real_three_290_to_300

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction

theorem solution : ∀ p : ℝ, (29/10:ℝ) ≤ p →
    IsLeast {C : ℝ | ∀ n : ℕ,
      HasHlawkaConstant (lpNorm p : (Fin n → ℂ) → ℝ) C} (cyclicConstant p) := by
  intro p hp
  rcases le_total p 3 with upper | lower
  · exact HlawkaSchatten.DiagonalCutoff21.complex_least_of_real_three p
      (by linarith only [hp]) (Hlawka290.real_three_290_to_300 p hp upper)
  · exact HlawkaSchatten.DiagonalCutoff4.cutoff_300 p lower

#print axioms solution
