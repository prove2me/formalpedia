-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.m4PolicyPrePostOccupation
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T03:05:14.851125+00:00
-- url     : https://prove2.me/submissions/76f4196b-e3ee-410e-a7a0-d508bc1ff691

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Theorems.hex_17.hex_85.Thm_AvramDividend_Classical_rightLimit_eq_of_monotone_right_continuous
import Mathlib.Topology.Order.Monotone
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

/-- Pre- and post-payment reserve versions have the same occupation
clock, since a monotone cumulative record changes across a right limit
at only countably many calendar times. -/
theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (x : ℝ) (D : ℝ≥0 → Ω → ℝ) (hD : IsDividendStrategy 𝓕 D) (t : ℝ≥0) (ω : Ω) :
    negativeOccupation (riskProcess L x D) t ω =
      negativeOccupation (riskProcess L x (rightLimit D)) t ω := by
  let A (s : ℝ≥0) := D s ω
  let B : Set ℝ≥0 := {s | ¬ ContinuousAt A s}
  have hB : B.Countable := (hD.2.1 ω).countable_not_continuousAt
  have hNull : volume (((fun s : ℝ≥0 => (s:ℝ)) '' B)) = 0 := (hB.image _).measure_zero _
  have ha : ∀ᵐ r : ℝ ∂volume, r ∉ ((fun s : ℝ≥0 => (s:ℝ)) '' B) := by
    apply ae_iff.mpr
    rw [show {r : ℝ | ¬ (r ∉ ((fun s : ℝ≥0 => (s:ℝ)) '' B))} =
      ((fun s : ℝ≥0 => (s:ℝ)) '' B) by ext r; simp]
    exact hNull
  unfold negativeOccupation
  apply measure_congr
  filter_upwards [ha] with r hr
  apply propext
  change (0 < r ∧ r ≤ (t:ℝ) ∧ riskProcess L x D r.toNNReal ω < 0) ↔
    (0 < r ∧ r ≤ (t:ℝ) ∧ riskProcess L x (rightLimit D) r.toNNReal ω < 0)
  by_cases h : 0 < r
  · have hcont : ContinuousAt A r.toNNReal := by
      by_contra hn
      exact hr ⟨r.toNNReal,hn,Real.coe_toNNReal _ h.le⟩
    have H := rightLimit_eq_of_monotone_right_continuous D ω r.toNNReal
      (hD.2.1 ω) hcont.continuousWithinAt
    simp [riskProcess,H]
  · simp [h]
