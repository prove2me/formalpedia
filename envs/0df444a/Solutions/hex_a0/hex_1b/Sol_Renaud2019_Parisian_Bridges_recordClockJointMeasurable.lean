-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.recordClockJointMeasurable
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T00:54:39.053693+00:00
-- url     : https://prove2.me/submissions/fa80340d-dc45-4f2c-a8b3-e2a4454a038c

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Theorems.hex_b6.hex_26.Thm_AvramDividend_Classical_avram_ws01e_b_runningSup_gt_iff_strict_upcrossing_before_horizon
import Theorems.hex_ec.hex_fe.Thm_AvramDividend_Classical_levy_runningSup_joint_time_path_measurable
import Theorems.hex_8f.hex_7a.Thm_AvramDividend_Classical_runningSup_isDividendStrategy
import Theorems.hex_99.hex_22.Thm_AvramDividend_Classical_runningSup_eq_rawSup_nonneg
import Theorems.hex_84.hex_8f.Thm_AvramDividend_Classical_runningSup_monotone_and_path_le
import Theorems.hex_f0.hex_c2.Thm_AvramDividend_Classical_runningSup_right_continuous_of_right_continuous
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

/-- The regulator is continuous on each actual path, and the strict record
clock is measurable jointly in level and sample. The zero level is retained. -/
theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) :
    (∀ ω, Continuous (fun t => runningSup L t ω)) ∧
    Measurable (fun z : ℝ × Ω => firstUp L 0 (max 0 z.1) z.2) := by
  refine ⟨?_,?_⟩
  · intro ω
    rw [continuous_iff_continuousAt]
    intro t
    apply continuousAt_iff_continuous_left_right.mpr
    have H := runningSup_monotone_and_path_le L ω
    exact ⟨(runningSup_isDividendStrategy L).2.2.1 ω t,
      runningSup_right_continuous_of_right_continuous (fun s => L.X s ω)
        (fun s => runningSup L s ω) H.1 H.2 (fun s => (runningSup_eq_rawSup_nonneg L s ω).1)
        (L.rightCont ω) t⟩
  · let τ (z : ℝ × Ω) := firstUp L 0 (max 0 z.1) z.2
    have hClock (a : ℝ≥0) : {z | τ z < (a : ℝ≥0∞)} =
        {z | max 0 z.1 < runningSup L a z.2} := by
      ext z
      have H := avram_ws01e_b_runningSup_gt_iff_strict_upcrossing_before_horizon L
        (max 0 z.1) (le_max_left _ _) z.2 a
      simpa only [τ,firstUp,if_pos (le_max_left (0:ℝ) z.1),sub_zero,mem_ofPred_eq,twoSidedExitUpTimeCorrected] using H.symm
    have hM (a : ℝ≥0) : MeasurableSet {z | τ z < (a : ℝ≥0∞)} := by
      rw [hClock]
      exact measurableSet_lt (measurable_const.max measurable_fst)
        ((levy_runningSup_joint_time_path_measurable L).comp (measurable_const.prodMk measurable_snd))
    apply measurable_of_Iio
    intro a
    by_cases ha : a = ⊤
    · rw [ha]
      have hU : τ ⁻¹' Iio (⊤ : ℝ≥0∞) = ⋃ n : ℕ, {z | τ z < ((n : ℝ≥0) : ℝ≥0∞)} := by
        ext z
        simp only [mem_preimage,mem_Iio,mem_iUnion,mem_setOf_eq]
        constructor
        · intro hz
          obtain ⟨n,hn⟩ := exists_nat_gt (τ z).toReal
          refine ⟨n,?_⟩
          exact (ENNReal.toReal_lt_toReal hz.ne ENNReal.coe_ne_top).mp (by simpa using hn)
        · rintro ⟨n,hn⟩
          exact hn.trans ENNReal.coe_lt_top
      rw [hU]
      exact MeasurableSet.iUnion fun n => hM n
    · have hEq : (a.toNNReal : ℝ≥0∞) = a := ENNReal.coe_toNNReal ha
      rw [←hEq]
      exact hM _
