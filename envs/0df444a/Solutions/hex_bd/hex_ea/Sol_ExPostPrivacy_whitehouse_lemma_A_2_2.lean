-- Prove2me | solution 2 for ExPostPrivacy.whitehouse_lemma_A_2
-- status  : ACCEPTED   (prove)
-- author  : @madhavs
-- created : 2026-12-12T05:32:55.487089+00:00
-- url     : https://prove2.me/submissions/f0683a0d-8e59-46b0-827c-6f1890f73292

import Theorems.hex_52.hex_10.Thm_ExPostPrivacy_gaussian_test_version
import Theorems.hex_c5.hex_a0.Thm_ExPostPrivacy_continuous_log_max
import Definitions.hex_8d.hex_64.Def_ExPostPrivacy_Refinement

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal
open ExPostPrivacy

theorem solution {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (B : ℝ≥0 → Ω → ℝ) (hB : IsBrownianReal B μ) (β : ℝ) (hb : 0 < β) (hb' : β < 1)
    (a b : ℝ) (ha : 0 < a) (hc : 0 < b) (hab : Real.exp (-(2*a*b)) = β) :
    μ {w | ∃ t : ℝ≥0, a*(t : ℝ) + b ≤ B t w} = ENNReal.ofReal β := by
  obtain ⟨B₁,hB₁,h0,ht,hl,hm⟩ := gaussian_test_version μ B hB (2*a) 0 le_rfl (Or.inl (by positivity))
  have h := continuous_log_max μ _ h0 ht hl hm (2*a*b) (by positivity)
  rw [hab] at h
  refine Eq.trans (measure_congr ?_) h
  filter_upwards [hB₁] with w hw
  apply propext
  apply exists_congr
  intro t
  simp only [hw]
  simp only [zero_mul,add_zero,Real.log_one,zero_div,sub_zero]
  constructor
  · intro hi
    nlinarith [mul_le_mul_of_nonneg_left hi ha.le]
  · intro hi
    apply le_of_mul_le_mul_left _ ha
    nlinarith
