-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.reflectedPrefixComparison
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T00:54:39.05116+00:00
-- url     : https://prove2.me/submissions/8cfd5e7e-a76b-419b-b139-84c9c589c401

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Theorems.hex_ca.hex_03.Thm_AvramDividend_Classical_firstUpcrossing_prethreshold_le
import Theorems.hex_99.hex_22.Thm_AvramDividend_Classical_runningSup_eq_rawSup_nonneg
import Theorems.hex_1c.hex_cc.Thm_AvramDividend_Classical_riskProcess_barrier_before_firstUpcrossing_eq_raw
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

/-- At the diagonal barrier start, before a finite next record the regulator
lies between zero and the record height. Starting below the barrier there
are no payments before the first crossing of that barrier. -/
theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (b : ℝ) :
    (∀ a ≥ 0, ∀ ω (u : ℝ≥0), (u:ℝ≥0∞) = firstUp L 0 a ω →
      ∀ t < u,
        b-a+L.X t ω ≤ riskProcess L b (barrierStrategy L b b) t ω ∧
        riskProcess L b (barrierStrategy L b b) t ω ≤ b+L.X t ω) ∧
    ∀ x ≤ b, ∀ ω (u : ℝ≥0), (u:ℝ≥0∞) = firstUp L 0 (b-x) ω →
      ∀ t < u, riskProcess L x (barrierStrategy L x b) t ω = x+L.X t ω := by
  constructor
  · intro a ha ω u hu t ht
    have hu' : (u:ℝ≥0∞) = ⨅ (s : ℝ≥0) (_ : a < L.X s ω), (s:ℝ≥0∞) := by
      simpa [firstUp,twoSidedExitUpTimeCorrected,ha] using hu
    have hp := firstUpcrossing_prethreshold_le L a ω u hu'
    have hS0 := (runningSup_eq_rawSup_nonneg L t ω).2
    have hSt : runningSup L t ω ≤ a := by
      rw [(runningSup_eq_rawSup_nonneg L t ω).1]
      letI : Nonempty (Icc (0:ℝ≥0) t) := ⟨⟨0,le_rfl,zero_le⟩⟩
      exact ciSup_le fun s => hp s.1 (s.2.2.trans_lt ht)
    have hD : 0 ≤ barrierStrategy L b b t ω ∧ barrierStrategy L b b t ω ≤ a := by
      by_cases h : t = 0
      · simp [barrierStrategy,h,ha]
      · simp only [barrierStrategy,h,if_false,sub_self,zero_add,←(runningSup_eq_rawSup_nonneg L t ω).1]
        rw [max_eq_right hS0]
        exact ⟨hS0,hSt⟩
    unfold riskProcess
    exact ⟨by linarith [hD.2],by linarith [hD.1]⟩
  · intro x hx ω u hu t ht
    have hu' : (u:ℝ≥0∞) = ⨅ (s : ℝ≥0) (_ : b-x < L.X s ω), (s:ℝ≥0∞) := by
      simpa [firstUp,twoSidedExitUpTimeCorrected,sub_nonneg.mpr hx] using hu
    exact riskProcess_barrier_before_firstUpcrossing_eq_raw L x b ω u t hu' ht
