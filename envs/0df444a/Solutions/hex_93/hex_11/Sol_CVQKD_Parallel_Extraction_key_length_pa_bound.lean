-- Prove2me | solution 1 for CVQKD.Parallel.Extraction.key_length_pa_bound
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:18:11.536954+00:00
-- url     : https://prove2.me/submissions/820e2615-94bb-4c6f-aebd-c1f39a8f0373

import Definitions.hex_da.hex_9a.Def_CVQKD_Parallel_Extraction_Blocks
import Definitions.hex_13.hex_47.Def_CVQKD_Parallel_Extraction_Collision
import Definitions.hex_8e.hex_25.Def_CVQKD_Parallel_Extraction_Whitening
import Definitions.hex_53.hex_36.Def_CVQKD_TraceClass_TraceNormCharacterization
import Definitions.hex_a5.hex_99.Def_CVQKD_TraceClass_TraceNormFinite
import Mathlib.Analysis.SpecialFunctions.Log.Base

noncomputable section

section
/-! Approximation, removed-positive-branch cost, and conditional extraction.
No statement here establishes the pre-hashing premises for reconciliation. -/

set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder
namespace CVQKD.Parallel.Extraction
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC

variable {Z K F E : Type*} [Fintype Z] [Fintype K] [Fintype F]
  [DecidableEq K] [Nonempty K]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- The stated logarithmic key-length condition implies the exact squared
privacy-amplification inequality with a1=A*2^(m+r_ver)/L. -/
private theorem key_length_power_bound (ell m rver : ℕ) (A L εPA : ℝ)
    (hA : 0 < A) (hL : 0 < L) (hε : 0 < εPA)
    (hlen : (ell : ℝ) ≤ Real.logb 2 L - Real.logb 2 A - (m : ℝ) - (rver : ℝ) -
      2 * Real.logb 2 (1 / εPA)) :
    (2 : ℝ) ^ ell * (A * (2 : ℝ) ^ (m + rver) / L) ≤ εPA ^ 2 := by
  have hlog : Real.logb 2 ((2 : ℝ) ^ ell * (A * (2 : ℝ) ^ (m + rver) / L)) =
      (ell : ℝ) + Real.logb 2 A + (m : ℝ) + (rver : ℝ) - Real.logb 2 L := by
    rw [Real.logb_mul (by positivity) (by positivity),
      Real.logb_div (by positivity) hL.ne', Real.logb_mul hA.ne' (by positivity),
      Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
    push_cast
    ring
  have hinv : Real.logb 2 (1 / εPA) = -Real.logb 2 εPA := by
    rw [one_div, Real.logb_inv]
  apply (Real.logb_le_logb (by norm_num : (1 : ℝ) < 2) (by positivity) (by positivity)).mp
  rw [hlog, Real.logb_pow]
  rw [hinv] at hlen
  norm_num
  linarith
end CVQKD.Parallel.Extraction
end

/-! Approximation, removed-positive-branch cost, and conditional extraction.
No statement here establishes the pre-hashing premises for reconciliation. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder
open CVQKD
open CVQKD.Parallel
open CVQKD.Parallel.Extraction
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC
variable {Z K F E : Type*} [Fintype Z] [Fintype K] [Fintype F]
  [DecidableEq K] [Nonempty K]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem solution (ell m rver : ℕ) (A L εPA : ℝ)
    (hA : 0 < A) (hL : 0 < L) (hε : 0 < εPA)
    (hlen : (ell : ℝ) ≤ Real.logb 2 L - Real.logb 2 A - (m : ℝ) - (rver : ℝ) -
      2 * Real.logb 2 (1 / εPA)) :
    (1 / 2 : ℝ) * Real.sqrt ((2 : ℝ) ^ ell * (A * (2 : ℝ) ^ (m + rver) / L)) ≤ εPA / 2 := by
  have hs := Real.sqrt_le_sqrt (key_length_power_bound ell m rver A L εPA hA hL hε hlen)
  rw [Real.sqrt_sq hε.le] at hs
  linarith
