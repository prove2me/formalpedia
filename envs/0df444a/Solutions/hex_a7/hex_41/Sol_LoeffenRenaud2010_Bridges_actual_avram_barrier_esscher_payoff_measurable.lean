-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.actual_avram_barrier_esscher_payoff_measurable
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T10:19:47.432822+00:00
-- url     : https://prove2.me/submissions/14ee033b-0db8-4197-a109-d98cdcf487a8

import Theorems.hex_bb.hex_fb.Thm_AvramDividend_Classical_ruinTime_measurable
import Theorems.hex_74.hex_15.Thm_AvramDividend_Classical_barrierStrategy_right_continuous_of_le
import Theorems.hex_32.hex_b4.Thm_AvramDividend_Classical_barrierStrategy_admissibleLe_nonnegative_barrier
import Theorems.hex_17.hex_85.Thm_AvramDividend_Classical_rightLimit_eq_of_monotone_right_continuous
import Theorems.hex_8a.hex_af.Thm_AvramDividend_Classical_rightContinuous_measurable_sections_joint_evaluation
import Theorems.hex_60.hex_9c.Thm_AvramDividend_Classical_riskProcess_measurable
import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

open MeasureTheory Set Filter AvramDividend.Classical
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (q θ b x : ℝ) (hx : 0 ≤ x) (hxb : x ≤ b) :
    Measurable (fun w : Ω =>
      let D := barrierStrategy X x b
      let t := ruinTime X x D w
      if t = ⊤ then 0 else
        Real.exp (-q*t.toReal + θ*LoeffenRenaud2010.terminalSurplus X x D w)) := by
  let D := barrierStrategy X x b
  let T (w : Ω) := ruinTime X x D w
  have hD := (AvramDividend.Classical.barrierStrategy_admissibleLe_nonnegative_barrier
    X x b hx (hx.trans hxb)).1
  have hmT : Measurable T := AvramDividend.Classical.ruinTime_measurable X x D hD.1
  have hR (w : Ω) (t : ℝ≥0) : ContinuousWithinAt (fun s => D s w) (Ici t) t :=
    AvramDividend.Classical.barrierStrategy_right_continuous_of_le X x b hxb w t
  have hL (w : Ω) (t : ℝ≥0) : rightLimit D t w = D t w :=
    AvramDividend.Classical.rightLimit_eq_of_monotone_right_continuous D w t (hD.1.2.1 w) (hR w t)
  have he (w : Ω) : LoeffenRenaud2010.terminalSurplus X x D w =
      riskProcess X x D (T w).toNNReal w := by simp [LoeffenRenaud2010.terminalSurplus,hL,T,riskProcess]
  have hr (w : Ω) (t : ℝ≥0) :
      ContinuousWithinAt (fun s => riskProcess X x D s w) (Ici t) t :=
    (continuousWithinAt_const.add (X.rightCont w t)).sub (hR w t)
  have hm (t : ℝ≥0) : Measurable (riskProcess X x D t) :=
    (measurable_const.add ((X.adapted t).mono (𝓕.le t) le_rfl)).sub
        ((hD.1.2.2.2 t).mono (𝓕.le t) le_rfl)
  have hJ := AvramDividend.Classical.rightContinuous_measurable_sections_joint_evaluation
      (riskProcess X x D) hm hr
  change Measurable (fun w => if T w = ⊤ then 0 else
    Real.exp (-q*(T w).toReal + θ*LoeffenRenaud2010.terminalSurplus X x D w))
  simp_rw [he]
  exact Measurable.ite (hmT (measurableSet_singleton _)) measurable_const
    (Real.continuous_exp.measurable.comp
      (((ENNReal.measurable_toReal.comp hmT).const_mul (-q)).add
        ((hJ.comp ((ENNReal.measurable_toNNReal.comp hmT).prodMk measurable_id)).const_mul θ)))
