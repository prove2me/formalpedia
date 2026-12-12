-- Prove2me | solution 1 for YM247.bad_plaquette_exponent_bound
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-12T15:21:27.934785+00:00
-- url     : https://prove2.me/submissions/fee39e27-d804-4946-a178-fe98c2a19fdd

import Definitions.hex_1e.hex_08.Def_Core_8FR9F1

set_option maxRecDepth 200000
open YM247
theorem solution (gamma M betaF T E : Int)
    (hg : 0 ≤ gamma) (hE : 0 ≤ E) (hTE : E ≤ T)
    (hdom : 2 * M * (betaF * betaF) ≤ gamma * E) :
    gamma * (E * E) ≤ 2 * gamma * (T * T) - 2 * M * (betaF * betaF) * T := by
  have sm : ∀ t : Int, 0 ≤ t * t := by
    intro t
    rcases Int.le_total 0 t with h | h
    · exact Int.mul_nonneg h h
    · exact Int.mul_nonneg_of_nonpos_of_nonpos h h
  have hT : 0 ≤ T := by omega
  have h1 := Int.mul_le_mul_of_nonneg_right hdom hT
  have e : 2 * gamma * (T * T) - gamma * (E * E) - gamma * E * T = gamma * ((T - E) * (2 * T + E)) := by grind
  have h2 := Int.mul_nonneg hg (Int.mul_nonneg (by omega : (0:Int) ≤ T - E) (by omega : (0:Int) ≤ 2 * T + E))
  have e2 : 2 * M * (betaF * betaF) * T = 2 * M * (betaF * betaF) * T := rfl
  omega
