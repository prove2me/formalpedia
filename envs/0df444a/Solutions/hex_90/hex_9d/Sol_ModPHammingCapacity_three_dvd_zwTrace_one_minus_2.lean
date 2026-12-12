-- Prove2me | solution 2 for ModPHammingCapacity.three_dvd_zwTrace_one_minus
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T22:56:10.53509+00:00
-- url     : https://prove2.me/submissions/24b14e02-28da-4993-bbfc-88bd4aa6da03

import Definitions.hex_ed.hex_16.Def_ModPHammingCapacity_9KYBYH

open ModPHammingCapacity

theorem solution (z : Int × Int) :
    3 ∣ zwTrace (zwMul z (1, -1)) := by
  rcases z with ⟨a, b⟩
  refine ⟨a, ?_⟩
  simp only [zwTrace, zwMul]
  omega
