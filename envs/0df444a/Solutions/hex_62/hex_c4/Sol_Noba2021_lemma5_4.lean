-- Prove2me | solution 1 for Noba2021.lemma5_4
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T14:58:03.548314+00:00
-- url     : https://prove2.me/submissions/b6673d2b-1f3c-4f57-ae63-d95ee75fdfc9

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_34.hex_48.Thm_Noba2021_lemma3_2
import Theorems.hex_cd.hex_84.Thm_Noba2021_lemma3_3
import Theorems.hex_b9.hex_56.Thm_Noba2021_Bridges_barrierValueContinuityFromFiniteCash
import Mathlib
open MeasureTheory ProbabilityTheory Set Noba2021
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ) (M : Model P F)
    (hM : Base M) (q : ℝ) (hq : 0 < q) (β a : ℝ) (ha : Eligible M a) :
    Continuous (v M q β a) ∧
      (∀ x ≥ a, v M q β a x = v M q β a a + x-a) ∧
      (∀ x ≤ 0, v M q β a x = v M q β a 0 + β*x) := by
  refine Noba2021.Bridges.barrierValueContinuityFromFiniteCash P F M q a β hq.le ha (fun x _ => ?_)
  rcases ha with h | ⟨rfl,h⟩
  · exact (Noba2021.lemma3_2 P F M hM q hq a x h).2
  · exact (Noba2021.lemma3_3 P F M hM q hq x h).2
