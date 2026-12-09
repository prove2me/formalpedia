-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.finiteRecordClockShift
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T02:22:21.64451+00:00
-- url     : https://prove2.me/submissions/30067f95-8587-46f0-9260-e602fa6516e0

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Theorems.hex_aa.hex_12.Thm_Renaud2019_Parisian_Bridges_weakDeterministicUpperPassageRestart
import Theorems.hex_01.hex_44.Thm_AvramDividend_Classical_firstUpcrossing_value_eq_threshold
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (a h : ℝ) (ha : 0 ≤ a) (hh : 0 ≤ h) (ω : Ω) (u : ℝ≥0)
    (hu : (u:ℝ≥0∞) = firstUp L 0 a ω) :
    firstUp L 0 (a+h) ω = (u:ℝ≥0∞)+
      ⨅ (s : ℝ≥0) (_ : h < L.X (u+s) ω - L.X u ω), (s:ℝ≥0∞) := by
  have hu' : (u:ℝ≥0∞) = ⨅ (s : ℝ≥0) (_ : a < L.X s ω), (s:ℝ≥0∞) := by
    simpa [firstUp,twoSidedExitUpTimeCorrected,ha] using hu
  have hM : (u:ℝ≥0∞) ≤ ⨅ (s : ℝ≥0) (_ : a+h < L.X s ω), (s:ℝ≥0∞) := by
    rw [hu']
    exact le_iInf fun s => le_iInf fun hs =>
      iInf_le_of_le s (iInf_le_of_le (lt_of_le_of_lt (by linarith : a ≤ a+h) hs) le_rfl)
  have he (s : ℝ≥0) : a+h < L.X (u+s) ω ↔ h < L.X (u+s) ω-L.X u ω := by
    rw [firstUpcrossing_value_eq_threshold L a ha ω u hu']
    constructor <;> intro H <;> linarith
  have H := Bridges.weakDeterministicUpperPassageRestart (f := fun s => L.X s ω) (a+h) u hM
  simpa only [firstUp,if_pos (add_nonneg ha hh),sub_zero,twoSidedExitUpTimeCorrected,he] using H
