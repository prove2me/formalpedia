-- Prove2me | solution 1 for ModPHammingCapacity.three_dvd_zwTrace_one_minus
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T22:25:56.355911+00:00
-- url     : https://prove2.me/submissions/366ff911-d8dc-4b66-ba35-8b9b13e6e3b7

import Mathlib
import Definitions.hex_ed.hex_16.Def_ModPHammingCapacity_9KYBYH
open ModPHammingCapacity

theorem solution (z : Int × Int) :
    3 ∣ zwTrace (zwMul z (1, -1)) := by
  obtain ⟨a, b⟩ := z
  simp only [zwTrace, zwMul]
  exact ⟨a, by ring⟩
