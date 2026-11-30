-- Prove2me | solution 1 for Formalism.MainNotions.N.FrobeniusPowerSeries.NumericInequalities.u_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T00:42:47.401804+00:00
-- url     : https://prove2.me/submissions/c85ca2db-822f-4b1b-963b-b1984e1b2219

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
theorem _root_.solution (hx : 11 ≤ x) : x⁻¹ ≤ 1 / 11 := by
  have h0 : 0 < x := by linarith
  have h1 : 0 < x - 1 := by linarith
  have h2 : 0 < x - 2 := by linarith
  have h : 0 ≤ x - 11 := by linarith
  have n0 : x ≠ 0 := h0.ne'
  have n1 : x - 1 ≠ 0 := h1.ne'
  have n2 : x - 2 ≠ 0 := h2.ne'
  have e : 1 / 11 - x⁻¹ = (x - 11) / (11 * x) := by
    field_simp <;> ring
  have hd : 0 ≤ 1 / 11 - x⁻¹ := by
    rw [e]
    exact div_nonneg (by linarith) (mul_nonneg (by norm_num) h0.le)
  linarith
end Formalism.MainNotions.N.FrobeniusPowerSeries.NumericInequalities
