-- Prove2me | solution 1 for Formalism.MainNotions.N.FrobeniusPowerSeries.realA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T12:56:00.673035+00:00
-- url     : https://prove2.me/submissions/85250527-0bc2-4d1e-80bc-a897dbdf3e7c

import Definitions.hex_4d.hex_15.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ConstantCoeffResidueUXPow
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Definitions.hex_b4.hex_dd.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ContentBoundLevelIdeal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.FrobeniusPowerSeries
open PowerSeries
namespace Formalism.MainNotions.N.FrobeniusPowerSeries
theorem _root_.solution (L w' Bq hh lg wS : ℝ) (hL : 11 ≤ L) (hw' : 0 ≤ w') (hBq : 0 ≤ Bq) (hhh : 0 ≤ hh)
    (hlg : 0 ≤ lg) (hwS : w' / L ≤ wS) :
    (L / (L - 1)) * max 0 (w' - Bq + hh + 2 + lg) ≤ max 0 (w' - Bq + 16 / 5 * (hh + wS + lg + 1)) := by
  have hL0 : (0 : ℝ) < L := by linarith
  have hL1 : (0 : ℝ) < L - 1 := by linarith
  have hw : w' ≤ wS * L := by rwa [div_le_iff₀ hL0] at hwS
  have hS : 0 ≤ wS := le_trans (div_nonneg hw' hL0.le) hwS
  rcases le_total (w' - Bq + hh + 2 + lg) 0 with hx | hx
  · rw [max_eq_left hx, mul_zero]
    exact le_max_left _ _
  · rw [max_eq_right hx]
    apply le_max_of_le_right
    rw [div_mul_eq_mul_div, div_le_iff₀ hL1]
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ L - 11 by linarith) hS, mul_nonneg (show (0 : ℝ) ≤ L - 11 by linarith) hhh,
      mul_nonneg (show (0 : ℝ) ≤ L - 11 by linarith) hlg, mul_nonneg (show (0 : ℝ) ≤ L - 11 by linarith) hBq]
end Formalism.MainNotions.N.FrobeniusPowerSeries
