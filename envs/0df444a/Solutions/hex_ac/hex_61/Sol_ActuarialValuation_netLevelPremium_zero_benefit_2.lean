-- Prove2me | solution 2 for ActuarialValuation.netLevelPremium_zero_benefit
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:28:11.592057+00:00
-- url     : https://prove2.me/submissions/3fb3a3aa-a8a0-4672-a67c-0781b2f0bc23

import Mathlib
import Definitions.hex_d5.hex_1a.Def_actuarial_termAssurancePV
import Definitions.hex_f5.hex_31.Def_actuarial_netLevelPremium
open MeasureTheory
open ActuarialValuation
theorem solution {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (K : Ω → ℕ) (hK : Measurable K)
    (v : ℝ) (n : ℕ)
    :
    netLevelPremium P K v n 0 = 0 := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold netLevelPremium; first | fun_prop | continuity | measurability | simp_all | aesop)
