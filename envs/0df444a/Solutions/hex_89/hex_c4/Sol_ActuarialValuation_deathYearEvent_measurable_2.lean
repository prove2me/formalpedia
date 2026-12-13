-- Prove2me | solution 2 for ActuarialValuation.deathYearEvent_measurable
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:26:49.686342+00:00
-- url     : https://prove2.me/submissions/ded34596-3af2-4c5a-89ea-8525b3d611c1

import Mathlib
import Definitions.hex_ab.hex_ae.Def_actuarial_deathYearEvent
open MeasureTheory
open ActuarialValuation
theorem solution {Ω : Type*} [MeasurableSpace Ω]
    (K : Ω → ℕ) (hK : Measurable K)
    (k : ℕ)
    :
    MeasurableSet (deathYearEvent K k) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold deathYearEvent; first | fun_prop | continuity | measurability | simp_all | aesop)
