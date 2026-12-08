-- Prove2me | solution 1 for Helfgott.expSum_norm_sq_circle_integral_book
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-08T12:59:58.613379+00:00
-- url     : https://prove2.me/submissions/6c8096e9-16a3-41d8-83bf-1d0e81715909

import Mathlib
import Definitions.hex_d8.hex_f2.Def_Helfgott_ArcCounting
import Definitions.hex_09.hex_d3.Def_Helfgott_LargeSieveWeights
import Definitions.hex_1a.hex_0c.Def_Helfgott_LargeSieveArcs
import Definitions.hex_a9.hex_00.Def_Helfgott_LargeSieveFarc
import Theorems.hex_f0.hex_1e.Thm_Helfgott_expSum_continuous_book
import Theorems.hex_c8.hex_97.Thm_Helfgott_setIntegral_norm_sq_expSum_book
open MeasureTheory Set Finset
open scoped BigOperators

open Helfgott

lemma integral_circle_eq_period_b {t : ℝ} {h : AddCircle (1 : ℝ) → ℝ}
    (hh : AEStronglyMeasurable h) :
    ∫ α, h α = ∫ β in Ioc t (t + 1), h (((β : ℝ)) : AddCircle (1 : ℝ)) := by
  have hp : MeasurePreserving ((↑) : ℝ → AddCircle (1 : ℝ))
      (volume.restrict (Ioc t (t + 1))) := AddCircle.measurePreserving_mk (T := 1) t
  have hh' : AEStronglyMeasurable h
      (Measure.map ((↑) : ℝ → AddCircle (1 : ℝ)) (volume.restrict (Ioc t (t + 1)))) := by
    rw [hp.map_eq]
    exact hh
  rw [← hp.map_eq]
  exact integral_map hp.measurable.aemeasurable hh'


theorem solution {a : ℕ → ℂ} (ha : Summable fun n => ‖a n‖) :
    ∫ α : AddCircle (1:ℝ), ‖expSum a α‖ ^ 2 = ∑' n, ‖a n‖ ^ 2 := by
  have hm : AEStronglyMeasurable fun α : AddCircle (1:ℝ) => ‖expSum a α‖ ^ 2 :=
    (((expSum_continuous_book ha).norm).pow 2).aestronglyMeasurable
  rw [integral_circle_eq_period_b (t := 0) hm]
  simpa using setIntegral_norm_sq_expSum_book ha
