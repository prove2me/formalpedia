-- Prove2me | solution 1 for V7.Stage7StrictRandomizedExpected.probability_success_le_delta
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:04:10.079586+00:00
-- url     : https://prove2.me/submissions/9054cee9-409a-4cc8-b42a-80910ba8a115

import Definitions.hex_ae.hex_9d.Def_V7_Proofs_Stage7StrictRandomizedExpected_Displacement
import Definitions.hex_e3.hex_ce.Def_V7_Proofs_Stage7StrictRandomizedExpected_Randomized

set_option autoImplicit true
open MeasureTheory
open V7 V7.Stage7StrictRandomizedExpected
open Stage6StrictDeterministic
namespace V7.Stage7StrictRandomizedExpected
theorem _root_.solution
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {good success : Set Ω} (hgood : MeasurableSet good)
    (hsubset : success ⊆ goodᶜ) {delta : ℝ}
    (hdelta0 : 0 < delta) (hdelta1 : delta < 1)
    (hmass : ENNReal.ofReal (1 - delta) ≤ μ good) :
    μ success ≤ ENNReal.ofReal delta := by
  calc
    μ success ≤ μ goodᶜ := measure_mono hsubset
    _ = 1 - μ good := by
      rw [measure_compl hgood (measure_ne_top μ good), measure_univ]
    _ ≤ 1 - ENNReal.ofReal (1 - delta) := tsub_le_tsub_left hmass 1
    _ = ENNReal.ofReal delta := by
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (by linarith : 0 ≤ 1 - delta)]
      congr 1
      ring
end V7.Stage7StrictRandomizedExpected
