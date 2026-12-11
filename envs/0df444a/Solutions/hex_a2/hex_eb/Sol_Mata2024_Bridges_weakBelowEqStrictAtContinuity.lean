-- Prove2me | solution 1 for Mata2024.Bridges.weakBelowEqStrictAtContinuity
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T19:48:14.921189+00:00
-- url     : https://prove2.me/submissions/60c08aed-11f8-4d7e-b3b0-70871275f82d

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type} (Y : ℝ≥0→Ω→ℝ) (ω : Ω) (a : ℝ)
    (hC : ContinuousAt (fun z => (strictBelow Y z ω : ℝ≥0∞)) a) :
    weakBelow Y a ω = strictBelow Y a ω := by
  have h1 : weakBelow Y a ω ≤ strictBelow Y a ω := by
    unfold weakBelow strictBelow
    apply sInf_le_sInf
    rintro t ⟨s, hs, rfl⟩
    exact ⟨s, hs.le, rfl⟩
  have h2 : ∀ a' : ℝ, a < a' → strictBelow Y a' ω ≤ weakBelow Y a ω := by
    intro a' ha'
    unfold weakBelow strictBelow
    apply sInf_le_sInf
    rintro t ⟨s, hs, rfl⟩
    exact ⟨s, lt_of_le_of_lt hs ha', rfl⟩
  apply le_antisymm h1
  have ht : Tendsto (fun z => (strictBelow Y z ω : ℝ≥0∞)) (𝓝[>] a) (𝓝 (strictBelow Y a ω : ℝ≥0∞)) :=
    hC.tendsto.mono_left nhdsWithin_le_nhds
  refine le_of_tendsto ht ?_
  filter_upwards [self_mem_nhdsWithin] with a' ha'
  exact h2 a' ha'
