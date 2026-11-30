-- Prove2me | solution 1 for ENNReal.lintegral_Lp_finsum_le_u0027__p2m_913460851a09
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T17:26:39.636009+00:00
-- url     : https://prove2.me/submissions/3aa423d7-e21d-479e-92cb-4bec743ec6ff

import Theorems.hex_76.hex_ee.Thm_ENNReal_lintegral_Lp_finsum_le
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Integral.MeanInequalities



open MeasureTheory ENNReal

open ENNReal

theorem solution {α : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℝ}
    {ι : Type*} {f : ι → α → ENNReal} {I : Finset ι}
    (hf : ∀ i ∈ I, AEMeasurable (f i) μ) (hp : 1 ≤ p) :
    (∫⁻ (a : α), (∑ i ∈ I, f i a) ^ p ∂μ) ^ (1 / p) ≤
      ∑ i ∈ I, (∫⁻ (a : α), f i a ^ p ∂μ) ^ (1 / p) := by
  simpa using ENNReal.lintegral_Lp_finsum_le hf hp
