-- Prove2me | solution 1 for HermitianMat.inner_ge_zero
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:00:33.75351+00:00
-- url     : https://prove2.me/submissions/62dc3976-98a1-4448-9947-afd10c094dd9

import Definitions.hex_cb.hex_5a.Def_CVQKD_Compat_QuantumInfo

noncomputable section

/-!
Pure-Mathlib compatibility layer replacing the small subset of Physlib/QuantumInfo
declarations used inside internal proofs of `CVQKD`.

No declaration from this module appears in the statements of
`CVQKD.Discrete.Tests.refined_security` or
`CVQKD.Discrete.Tests.radial_covariance_security`.
-/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open scoped BigOperators ComplexOrder MatrixOrder RealInnerProductSpace
open Matrix hiding le_iff
/-! ### 1. OrderClosedTopology for RCLike under ComplexOrder -/
/-! ### 2. Partial traces and rank-one PSD matrices -/
/-! ### 3. Unbundled MatrixMap and Complete Positivity (for FiniteTwirl) -/
/-! ### 4. HermitianMat structure, inner product, order, trace, posPart/negPart -/
open HermitianMat
variable {n : Type*} [Fintype n] [DecidableEq n]

theorem solution {A B : HermitianMat n ℂ} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    0 ≤ ⟪A, B⟫ := by
  have hAp := zero_le_iff.mp hA
  have hBp := zero_le_iff.mp hB
  rw [inner_eq_re_trace]
  have htr : (A.mat * B.mat).trace =
      (CFC.sqrt A.mat * B.mat * CFC.sqrt A.mat).trace := by
    rw [Matrix.trace_mul_cycle, CFC.sqrt_mul_sqrt_self A.mat hAp.nonneg]
  rw [htr]
  have hpos : (CFC.sqrt A.mat * B.mat * CFC.sqrt A.mat).PosSemidef := by
    have hs : (CFC.sqrt A.mat)ᴴ = CFC.sqrt A.mat := (CFC.sqrt_nonneg A.mat).isSelfAdjoint.star_eq
    simpa [hs] using hBp.mul_mul_conjTranspose_same (CFC.sqrt A.mat)
  exact (Complex.nonneg_iff.mp hpos.trace_nonneg).1
