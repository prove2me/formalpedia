-- Prove2me | solution 1 for Formalism.MainNotions.N.FrobeniusPowerSeries.NumericInequalities.inv_sub_one_sq_le_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T00:42:34.250563+00:00
-- url     : https://prove2.me/submissions/a08442cf-61b3-47cb-a400-e5b27468e58d

import Mathlib
import Definitions.hex_7c.hex_c6.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_InvSubOneSqLeInv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.FrobeniusPowerSeries Formalism.MainNotions.N.FrobeniusPowerSeries.NumericInequalities
variable {x : ℝ}
namespace Formalism.MainNotions.N.FrobeniusPowerSeries.NumericInequalities
theorem _root_.solution (hx : 11 ≤ x) : (x - 1)⁻¹ ^ 2 ≤ x⁻¹ := by
  have h0 : 0 < x := by linarith
  have h1 : 0 < x - 1 := by linarith
  have h2 : 0 < x - 2 := by linarith
  have h : 0 ≤ x - 11 := by linarith
  have n0 : x ≠ 0 := h0.ne'
  have n1 : x - 1 ≠ 0 := h1.ne'
  have n2 : x - 2 ≠ 0 := h2.ne'
  have e : x⁻¹ - (x - 1)⁻¹ ^ 2 = (x ^ 2 - 3 * x + 1) / (x * (x - 1) ^ 2) := by
    field_simp <;> ring
  have hd : 0 ≤ x⁻¹ - (x - 1)⁻¹ ^ 2 := by
    rw [e]
    exact div_nonneg (by nlinarith [h, mul_nonneg h h]) (mul_nonneg h0.le (sq_nonneg _))
  linarith
end Formalism.MainNotions.N.FrobeniusPowerSeries.NumericInequalities
