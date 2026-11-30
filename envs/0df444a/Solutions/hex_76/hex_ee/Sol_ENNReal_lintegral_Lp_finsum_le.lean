-- Prove2me | solution 1 for ENNReal.lintegral_Lp_finsum_le
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T09:04:11.847162+00:00
-- url     : https://prove2.me/submissions/af315f82-88a8-4aca-b064-99d70b87b2b2

import Definitions.hex_60.hex_d7.Def_SourceProof_207c996752776124a82ccc00
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Integral.MeanInequalities



open MeasureTheory ENNReal

open ENNReal

theorem solution {α : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℝ}
    {ι : Type*} {f : ι → α → ENNReal} {I : Finset ι}
    (hf : ∀ i ∈ I, AEMeasurable (f i) μ) (hp : 1 ≤ p) :
    (∫⁻ (a : α), (∑ i ∈ I, f i) a ^ p ∂μ) ^ (1 / p) ≤
      ∑ i ∈ I, (∫⁻ (a : α), f i a ^ p ∂μ) ^ (1 / p) := by
  first
  | exact Prove2MeSourceProof.h_207c996752776124a82ccc00
  | apply Prove2MeSourceProof.h_207c996752776124a82ccc00 <;> assumption
