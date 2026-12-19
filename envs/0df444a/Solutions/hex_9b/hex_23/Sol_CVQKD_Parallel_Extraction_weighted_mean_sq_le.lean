-- Prove2me | solution 1 for CVQKD.Parallel.Extraction.weighted_mean_sq_le
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:14:31.326689+00:00
-- url     : https://prove2.me/submissions/39209442-be86-487b-b8b6-7b18af084d52

import Definitions.hex_da.hex_9a.Def_CVQKD_Parallel_Extraction_Blocks
import Definitions.hex_13.hex_47.Def_CVQKD_Parallel_Extraction_Collision

noncomputable section

/-! Exact two-universal collision algebra in a real inner-product space.
Its positive Gram-pair premise will be proved for the whitened PSD matrices. -/
open scoped BigOperators RealInnerProductSpace
open CVQKD
open CVQKD.Parallel
open CVQKD.Parallel.Extraction
variable {Z K F V : Type*} [Fintype Z] [Fintype K] [Fintype F] [DecidableEq K]
variable [NormedAddCommGroup V] [InnerProductSpace ℝ V]
omit [Fintype Z] [Fintype K] [DecidableEq K]

theorem solution (p : F → ℝ) (hp : ProbabilityWeights p) (d : F → ℝ) :
    (∑ f, p f * d f) ^ 2 ≤ ∑ f, p f * (d f) ^ 2 := by
  have hs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
    (f := p) (g := fun f => p f * d f ^ 2) (r := fun f => p f * d f)
    (fun f _ => hp.1 f)
    (fun f _ => mul_nonneg (hp.1 f) (sq_nonneg _))
    (fun f _ => by ring_nf; exact le_rfl)
  simpa only [hp.2, one_mul] using hs
