-- Prove2me | solution 1 for Kyprianou.Ch05.levyDiscountedHitBoundAndCoverV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T09:41:33.470603+00:00
-- url     : https://prove2.me/submissions/ccd85d3c-dbb7-4562-9de8-fd0bd2954547

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
import Theorems.hex_51.hex_f9.Thm_Kyprianou_Ch05_levyClosedRangeMeasurableGraphV1
import Theorems.hex_e1.hex_38.Thm_Kyprianou_Ch05_discountedHitNullSuperlevelCoverV1
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal
set_option autoImplicit false

/-- The discounted hitting mean is bounded by one. For each positive threshold, choose a finite horizon with smaller exponential tail and use the established measurable null closed range graph and finite-horizon payoff estimate to obtain a closed null cover of its absolute superlevel. -/
theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℝ≥0 → Ω → ℝ) (hX : IsLevyProcess X P)
    (hRange : ∀ᵐ w ∂P, ∀ T : ℝ≥0,
      volume (closure ((fun t => X t w) '' Icc 0 T)) = 0)
    (H : ℝ → ℝ≥0∞)
    (hH : ∀ x, H x = ∫⁻ w, ⨆ t : Ioi (0 : ℝ≥0),
      if X t w = x then ENNReal.ofReal (Real.exp (-((t : ℝ≥0) : ℝ))) else 0 ∂P) :
    (∀ x, H x ≤ 1) ∧
    (∀ a : ℝ, 0 < a → ∃ C : Set ℝ, IsClosed C ∧ volume C = 0 ∧
      ∀ x, ENNReal.ofReal a ≤ H x → |x| ∈ C) := by
  constructor
  · intro x
    rw [hH x]
    calc
      _ ≤ ∫⁻ _ : Ω, (1 : ℝ≥0∞) ∂P := by
        apply lintegral_mono
        intro w
        apply iSup_le
        intro t
        split_ifs
        · rw [← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal
            (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (show 0 ≤ (t : ℝ≥0) from zero_le)))
        · exact zero_le
      _ = 1 := by simp
  · intro a ha
    have ha2 : 0 < a / 2 := div_pos ha zero_lt_two
    have hev := (tendsto_order.1 Real.tendsto_exp_neg_atTop_nhds_zero).2 (a / 2) ha2
    obtain ⟨T, hT, hT0⟩ := (hev.and (eventually_ge_atTop (0 : ℝ))).exists
    let S : ℝ≥0 := ⟨T, hT0⟩
    obtain ⟨A, hm, hc, hn, hcover⟩ :=
      Kyprianou.Ch05.levyClosedRangeMeasurableGraphV1 P X hX hRange S
    obtain ⟨C, hc', hz, hh⟩ := Kyprianou.Ch05.discountedHitNullSuperlevelCoverV1
      P X S A hm hc hn hcover a ha (show Real.exp (-(S : ℝ)) ≤ a / 2 from hT.le)
    refine ⟨C, hc', hz, ?_⟩
    intro x hx
    exact hh x (by rwa [← hH x])

