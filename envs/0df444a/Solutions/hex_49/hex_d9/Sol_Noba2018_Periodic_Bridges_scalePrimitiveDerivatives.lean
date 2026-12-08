-- Prove2me | solution 1 for Noba2018.Periodic.Bridges.scalePrimitiveDerivatives
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T18:41:07.921255+00:00
-- url     : https://prove2.me/submissions/e3f051e6-d778-4d3d-9bb5-f550b1c4e89f

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence
open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Noba2018.Periodic
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution (V : ℝ → ℝ) (hV0 : ∀ t < 0, V t = 0)
    (hVpos : ∀ t, 0 ≤ t → 0 ≤ V t) (hVc : ContinuousOn V (Ici 0))
    (hVmon : MonotoneOn V (Ici 0)) :
    Continuous (Wbar V) ∧ (∀ t ≠ 0, HasDerivAt (Wbar V) (V t) t) ∧
    ∀ t, HasDerivAt (Wdouble V) (Wbar V t) t := by
  have hm : Monotone V := by
    intro a b hab
    by_cases ha : 0 ≤ a
    · exact hVmon ha (ha.trans hab) hab
    · rw [hV0 a (lt_of_not_ge ha)]
      by_cases hb : 0 ≤ b
      · exact hVpos b hb
      · rw [hV0 b (lt_of_not_ge hb)]
  have hM : Measurable V := hm.measurable
  have hI (a b : ℝ) : IntervalIntegrable V volume a b := hm.intervalIntegrable
  have hW : Continuous (Wbar V) := intervalIntegral.continuous_primitive hI 0
  refine ⟨hW,?_,?_⟩
  · intro t ht
    have hc : ContinuousAt V t := by
      rcases lt_or_gt_of_ne ht with hn | hp
      · have he : V =ᶠ[𝓝 t] (fun _ : ℝ => (0 : ℝ)) := by
          filter_upwards [Iio_mem_nhds hn] with s hs
          exact hV0 s hs
        exact continuousAt_const.congr he.symm
      · exact (hVc t hp.le).continuousAt (Ici_mem_nhds hp)
    exact intervalIntegral.integral_hasDerivAt_right (hI 0 t)
      hM.stronglyMeasurable.stronglyMeasurableAtFilter hc
  · intro t
    exact intervalIntegral.integral_hasDerivAt_right (hW.intervalIntegrable 0 t)
      hW.stronglyMeasurable.stronglyMeasurableAtFilter hW.continuousAt
