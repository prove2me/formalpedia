-- Prove2me | solution 1 for ENNReal.rpow_finsetSum_le_finsetSum_rpow
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T09:04:12.246541+00:00
-- url     : https://prove2.me/submissions/2af4234d-0aa9-4fb6-9e92-696f5611f4fe

import Definitions.hex_95.hex_5b.Def_SourceProof_a2d1263065e6b93abd972bc4
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Integral.MeanInequalities



open MeasureTheory ENNReal

open ENNReal

theorem solution {p : ℝ} {ι : Type*} {I : Finset ι} {f : ι → ℝ≥0∞}
    (hp : 0 < p) (hp1 : p ≤ 1) : (∑ i ∈ I, f i) ^ p ≤ ∑ i ∈ I, f i ^ p := by
  first
  | exact Prove2MeSourceProof.h_a2d1263065e6b93abd972bc4
  | apply Prove2MeSourceProof.h_a2d1263065e6b93abd972bc4 <;> assumption
