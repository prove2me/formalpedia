-- Prove2me | solution 1 for CVQKD.Parallel.Extraction.secrecyDefect_eq
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:14:12.450577+00:00
-- url     : https://prove2.me/submissions/db7578d6-9e2d-4cf3-bff2-f9b186002f94

import Definitions.hex_da.hex_9a.Def_CVQKD_Parallel_Extraction_Blocks

noncomputable section

/-! Finite classical blocks, with the unhalved sum of genuine block norms.
The generic normed-space algebra will be instantiated with HermitianTC. -/
open scoped BigOperators
open CVQKD
open CVQKD.Parallel
open CVQKD.Parallel.Extraction
variable {Z K F V : Type*} [Fintype Z] [Fintype K] [Fintype F]
  [DecidableEq K] [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem solution (p : F → ℝ) (h : F → Z → K) (x : Z → V) :
    secrecyDefect p h x = (1 / 2 : ℝ) * ∑ f, p f * ∑ k,
      ‖pushforward (h f) x k - (Fintype.card K : ℝ)⁻¹ • ∑ z, x z‖ := by
  simp only [secrecyDefect, keyDefect, blockNorm, centered, uniformKey, sum_pushforward]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro f _
  ring
