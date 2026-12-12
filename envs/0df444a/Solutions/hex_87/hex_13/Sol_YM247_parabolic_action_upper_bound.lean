-- Prove2me | solution 1 for YM247.parabolic_action_upper_bound
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-12T15:21:25.858429+00:00
-- url     : https://prove2.me/submissions/f845ea99-5088-4f3a-89cc-1051d4b23eba

import Definitions.hex_1e.hex_08.Def_Core_8FR9F1

set_option maxRecDepth 200000
open YM247
theorem solution (gamma betaF r s : Int) :
    4 * gamma * (betaF * r - gamma * (r * r + s * s)) ≤ betaF * betaF := by
  have sm : ∀ t : Int, 0 ≤ t * t := by
    intro t
    rcases Int.le_total 0 t with h | h
    · exact Int.mul_nonneg h h
    · exact Int.mul_nonneg_of_nonpos_of_nonpos h h
  have e : betaF * betaF - 4 * gamma * (betaF * r - gamma * (r * r + s * s)) = (betaF - 2 * gamma * r) * (betaF - 2 * gamma * r) + 4 * ((gamma * s) * (gamma * s)) := by grind
  have := sm (betaF - 2 * gamma * r)
  have := sm (gamma * s)
  omega
