-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.actual_terminal_measurable
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T15:24:04.284335+00:00
-- url     : https://prove2.me/submissions/2290d22c-6908-4bac-970f-a87d37deeb10

import Theorems.hex_18.hex_94.Thm_AvramDividend_Classical_dividendStrategy_rightLimit_adapted_rightCont
import Theorems.hex_bb.hex_a8.Thm_AvramDividend_Classical_dividendStrategy_rightLimit_rightContinuous
import Theorems.hex_8a.hex_af.Thm_AvramDividend_Classical_rightContinuous_measurable_sections_joint_evaluation
import Theorems.hex_bb.hex_fb.Thm_AvramDividend_Classical_ruinTime_measurable
import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model

open MeasureTheory Set Filter AvramDividend.Classical
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (q x S K : ℝ) (D : ℝ≥0 → Ω → ℝ) (hD : IsDividendStrategy 𝓕 D) :
    Measurable (LoeffenRenaud2010.discountedTerminal X q x S K D) := by
  let T (w : Ω) := (ruinTime X x D w).toNNReal
  let R (t : ℝ≥0) (w : Ω) := x+X.X t w-rightLimit D t w
  have hmτ : Measurable (ruinTime X x D) := AvramDividend.Classical.ruinTime_measurable X x D hD
  have hmT : Measurable T := ENNReal.measurable_toNNReal.comp hmτ
  have hD' := AvramDividend.Classical.dividendStrategy_rightLimit_adapted_rightCont D hD
  have hR (t : ℝ≥0) : Measurable (R t) :=
    (measurable_const.add ((X.adapted t).mono (𝓕.le t) le_rfl)).sub
      ((hD' t).mono (𝓕.rightCont.le t) le_rfl)
  have hc (w : Ω) (t : ℝ≥0) : ContinuousWithinAt (fun s => R s w) (Ici t) t :=
    (continuousWithinAt_const.add (X.rightCont w t)).sub
      (AvramDividend.Classical.dividendStrategy_rightLimit_rightContinuous D hD w t)
  have hJoint := AvramDividend.Classical.rightContinuous_measurable_sections_joint_evaluation R hR hc
  have hV : Measurable (LoeffenRenaud2010.terminalSurplus X x D) :=
    hJoint.comp (hmT.prodMk measurable_id)
  unfold LoeffenRenaud2010.discountedTerminal
  exact Measurable.ite (hmτ (measurableSet_singleton _)) measurable_const
    ((Real.continuous_exp.measurable.comp ((ENNReal.measurable_toReal.comp hmτ).const_mul (-q))).mul
      (measurable_const.add (hV.const_mul _)))
