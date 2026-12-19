-- Prove2me | solution 1 for ChoresWMMS.alpha_lower_piece_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T02:55:28.509812+00:00
-- url     : https://prove2.me/submissions/519dbcc7-6de0-4f8e-b676-2ac4250b3232

import Theorems.hex_ce.hex_b7.Thm_ChoresWMMS_alpha_lower_piece_2_0
import Theorems.hex_24.hex_9d.Thm_ChoresWMMS_alpha_lower_piece_2_1
import Theorems.hex_0c.hex_1a.Thm_ChoresWMMS_alpha_lower_piece_2_2

open ChoresWMMS

theorem solution : ∀ ρ r : ℝ, 1 < ρ → ρ < r → (724420441/655360000 : ℝ) ≤ ρ → ρ ≤ (20621/5000 : ℝ) →
    (4.1242 : ℝ) ≤ ρ + (1 + Real.log (r / ρ)) / ((1 + Real.log ρ) / ρ - 1 / r) := by
  intro ρ r hρ hρr ha hb
  rcases le_or_gt ρ (36313967/32768000) with h1 | h1
  · exact alpha_lower_piece_2_0 ρ r hρ hρr ha h1
  rcases le_or_gt ρ (182788273/163840000) with h2 | h2
  · exact alpha_lower_piece_2_1 ρ r hρ hρr (le_of_lt h1) h2
  · exact alpha_lower_piece_2_2 ρ r hρ hρr (le_of_lt h2) hb
