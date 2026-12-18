-- Prove2me | solution 1 for OptCorrEqEFG.etr_bilinear_feasibility
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T05:56:50.599729+00:00
-- url     : https://prove2.me/submissions/4d06e369-3226-4513-b83c-ff00346815a6

import Theorems.hex_77.hex_a2.Thm_OptCorrEqEFG_quad_ball_bound
import Theorems.hex_19.hex_15.Thm_OptCorrEqEFG_etr_bilinear_of_quad_ball
open OptCorrEqEFG.BilinearGame ApproxPolySatCH.Main.Supplement

theorem solution : CookPvsNP.PolyReducible ETRLanguage language := by
  obtain ⟨c, hc⟩ := OptCorrEqEFG.quad_ball_bound
  exact OptCorrEqEFG.etr_bilinear_of_quad_ball c hc
