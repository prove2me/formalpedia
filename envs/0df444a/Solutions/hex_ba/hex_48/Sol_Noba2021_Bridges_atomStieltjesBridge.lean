-- Prove2me | solution 1 for Noba2021.Bridges.atomStieltjesBridge
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T13:18:41.257148+00:00
-- url     : https://prove2.me/submissions/95807e63-908a-4ffb-8944-dbbc4113ecbb

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib.Tactic
open MeasureTheory Set Filter Noba2021
open scoped NNReal Topology
set_option autoImplicit false

theorem solution (A : StieltjesFunction ℝ) (hA : ∀ t < 0, A t = 0) :
    pathMeasure (fun t : ℝ≥0 => A (t : ℝ)) = A.measure ∧ A.measure (Iio 0) = 0 := by
  classical
  constructor
  · have he : AvramDividend.BailOut.pathExt (fun t : ℝ≥0 => A (t : ℝ)) = ⇑A := by
      funext t
      by_cases ht : t < 0
      · simp [AvramDividend.BailOut.pathExt, ht, hA t ht]
      · simp [AvramDividend.BailOut.pathExt, ht, Real.coe_toNNReal t (le_of_not_gt ht)]
    have hm : Monotone (AvramDividend.BailOut.pathExt (fun t : ℝ≥0 => A (t : ℝ))) := he.symm ▸ A.mono
    unfold Noba2021.pathMeasure AvramDividend.BailOut.pathMeasure
    rw [dif_pos hm]
    have hEq : hm.stieltjesFunction = A := by
      ext t
      rw [hm.stieltjesFunction_eq, he, A.rightLim_eq]
    rw [hEq]

  · have hbot : Tendsto A atBot (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_lt_atBot (0 : ℝ)] with x hx
      exact (hA x hx).symm
    have hz : Tendsto A (𝓝[<] (0 : ℝ)) (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact (hA x hx).symm
    have hleft := tendsto_nhds_unique (A.mono.tendsto_leftLim (0 : ℝ)) hz
    rw [A.measure_Iio hbot, hleft, sub_self, ENNReal.ofReal_zero]
