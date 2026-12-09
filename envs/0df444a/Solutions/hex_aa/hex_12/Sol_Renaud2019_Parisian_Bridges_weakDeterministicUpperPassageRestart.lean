-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.weakDeterministicUpperPassageRestart
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T00:55:37.949393+00:00
-- url     : https://prove2.me/submissions/af91094a-e522-41fa-adfa-b5e2f4847e7d

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal
noncomputable section

/-- A weakly passed deterministic restart preserves the strict upper clock. -/
theorem solution {f : ℝ≥0 → ℝ} (a : ℝ)
    (s : ℝ≥0)
    (h : (s:ℝ≥0∞) ≤ ⨅ (t : ℝ≥0) (_ : a < f t), (t : ℝ≥0∞)) :
    (⨅ (t : ℝ≥0) (_ : a < f t), (t : ℝ≥0∞)) =
      (s:ℝ≥0∞) + ⨅ (u : ℝ≥0) (_ : a < f (s+u)), (u : ℝ≥0∞) := by
  let T := ⨅ (t : ℝ≥0) (_ : a < f t), (t : ℝ≥0∞)
  let R := ⨅ (u : ℝ≥0) (_ : a < f (s+u)), (u : ℝ≥0∞)
  have hc (t : ℝ≥0) (ht : a < f t) : (s : ℝ≥0∞) ≤ t :=
    h.trans (iInf_le_of_le t (iInf_le_of_le ht le_rfl))
  change T = (s:ℝ≥0∞)+R
  apply le_antisymm
  · have H : T-(s:ℝ≥0∞) ≤ R := by
      unfold R
      apply le_iInf
      intro u
      apply le_iInf
      intro hu
      apply tsub_le_iff_right.mpr
      exact iInf_le_of_le (s+u) (iInf_le_of_le hu (by rw [ENNReal.coe_add,add_comm]))
    calc
      T = (s:ℝ≥0∞)+(T-(s:ℝ≥0∞)) := (add_tsub_cancel_of_le h).symm
      _ ≤ _ := add_le_add_right H _
  · unfold T
    apply le_iInf
    intro t
    apply le_iInf
    intro ht
    have hs : s ≤ t := ENNReal.coe_le_coe.mp (hc t ht)
    have hf : s+(t-s) = t := add_tsub_cancel_of_le hs
    have hR : R ≤ (t-s : ℝ≥0) := iInf_le_of_le (t-s)
      (iInf_le_of_le (show a < f (s+(t-s)) by simpa only [hf] using ht) le_rfl)
    exact (add_le_add_right hR _).trans (by rw [← ENNReal.coe_add,hf])
