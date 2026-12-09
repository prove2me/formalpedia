-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.barrierReserveGeometry
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T02:22:05.037888+00:00
-- url     : https://prove2.me/submissions/d6d3890c-7523-46ac-ba6e-2b84da218393

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Theorems.hex_a0.hex_1b.Thm_Renaud2019_Parisian_Bridges_recordClockJointMeasurable
import Theorems.hex_99.hex_22.Thm_AvramDividend_Classical_runningSup_eq_rawSup_nonneg
import Theorems.hex_84.hex_8f.Thm_AvramDividend_Classical_runningSup_monotone_and_path_le
import Theorems.hex_8f.hex_7a.Thm_AvramDividend_Classical_runningSup_isDividendStrategy
import Theorems.hex_01.hex_44.Thm_AvramDividend_Classical_firstUpcrossing_value_eq_threshold
import Theorems.hex_92.hex_43.Thm_AvramDividend_Classical_firstUpcrossing_runningSup_sub_path_eq_zero
import Theorems.hex_f8.hex_b8.Thm_AvramDividend_Classical_drawdown_after_firstUpcrossing_shift
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

/-- For starts no higher than the barrier the reserve is adapted and
right-continuous. From any attained strict record level after reaching
the barrier, it is the shifted path reflected at the same barrier. -/
theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (x b : ℝ) (hxb : x ≤ b) :
    let U := riskProcess L x (barrierStrategy L x b)
    Adapted 𝓕 U ∧ (∀ ω t, ContinuousWithinAt (fun s => U s ω) (Ici t) t) ∧
    ∀ a ≥ b-x, ∀ ω (u : ℝ≥0),
      (u:ℝ≥0∞) = firstUp L 0 a ω →
      ∀ t : ℝ≥0, U (u+t) ω =
        b + L.X (u+t) ω - (⨆ s : Icc (0:ℝ≥0) t, L.X (u+s.1) ω) := by
  dsimp only
  let U := riskProcess L x (barrierStrategy L x b)
  let D := barrierStrategy L x b
  have hD (t : ℝ≥0) (ω : Ω) : D t ω = max 0 (x-b + runningSup L t ω) := by
    rcases eq_or_ne t 0 with rfl | ht
    · have hS0 := (runningSup_isDividendStrategy L).1 ω
      simp [D,barrierStrategy,hS0,max_eq_left (sub_nonpos.mpr hxb)]
    · simp only [D,barrierStrategy,if_neg ht,(runningSup_eq_rawSup_nonneg L t ω).1]
  refine ⟨?_,?_,?_⟩
  · intro t
    change Measurable[𝓕 t] (fun ω => x + L.X t ω - D t ω)
    simp_rw [hD]
    exact (measurable_const.add (L.adapted t)).sub
      (measurable_const.max (measurable_const.add ((runningSup_isDividendStrategy L).2.2.2 t)))
  · intro ω t
    change ContinuousWithinAt (fun s => x + L.X s ω - D s ω) (Ici t) t
    have H := (Bridges.recordClockJointMeasurable L).1 ω
    simp_rw [hD]
    exact (continuousWithinAt_const.add (L.rightCont ω t)).sub
      (continuous_const.max (continuous_const.add H)).continuousWithinAt
  · intro a ha ω u hu t
    have ha' : 0 ≤ a := (sub_nonneg.mpr hxb).trans ha
    have hu' : (u:ℝ≥0∞) = ⨅ (s : ℝ≥0) (_ : a < L.X s ω), (s:ℝ≥0∞) := by
      simpa [firstUp,twoSidedExitUpTimeCorrected,ha'] using hu
    have hX := firstUpcrossing_value_eq_threshold L a ha' ω u hu'
    have hD0 := firstUpcrossing_runningSup_sub_path_eq_zero L a ha' ω u hu'
    have hS : a ≤ runningSup L (u+t) ω := by
      rw [←hX]
      exact ((runningSup_monotone_and_path_le L ω).2 u).trans
        ((runningSup_monotone_and_path_le L ω).1 (by simp))
    have hB (r : ℝ≥0) : BddAbove ((fun s : ℝ≥0 => L.X s ω) '' Icc 0 r) := by
      refine ⟨runningSup L r ω,?_⟩
      rintro y ⟨s,hs,rfl⟩
      exact ((runningSup_monotone_and_path_le L ω).2 s).trans
        ((runningSup_monotone_and_path_le L ω).1 hs.2)
    have hShift := drawdown_after_firstUpcrossing_shift L 0 a ha' ω u
      (by simpa only [sub_zero] using hu') (hB u) t
    have hEq : ((fun r : ℝ≥0 => L.X (u+r) ω) '' Icc 0 t) =
        range (fun s : Icc (0:ℝ≥0) t => L.X (u+s.1) ω) := by
      ext z
      exact ⟨fun ⟨r,hr,hz⟩ => ⟨⟨r,hr⟩,hz⟩,fun ⟨r,hr⟩ => ⟨r.1,r.2,hr⟩⟩
    rw [hD0,zero_add,hEq] at hShift
    change x + L.X (u+t) ω - D (u+t) ω = _
    rw [hD,max_eq_right (by linarith)]
    change runningSup L (u+t) ω - L.X (u+t) ω = (⨆ s : Icc (0:ℝ≥0) t, L.X (u+s.1) ω) - L.X (u+t) ω at hShift
    linarith
