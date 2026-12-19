-- Prove2me | solution 1 for HermitianMat.posPart_add_negPart
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:14:14.274081+00:00
-- url     : https://prove2.me/submissions/fd903718-d443-4bfe-b154-8be37325b99f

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

theorem solution (A : HermitianMat n ℂ) : A⁺ - A⁻ = A := by
  apply HermitianMat.ext
  change A.H.cfc (fun x => max x 0) - A.H.cfc (fun x => max (-x) 0) = A.mat
  have h2 : ∀ x : ℝ, max x 0 - max (-x) 0 = x := by
    intro x
    by_cases hx : 0 ≤ x
    · simp [max_eq_left hx, max_eq_right (neg_nonpos.mpr hx)]
    · have hx' := le_of_lt (lt_of_not_ge hx)
      simp [max_eq_right hx', max_eq_left (neg_nonneg.mpr hx')]
  refine Eq.trans ?_ A.H.spectral_theorem.symm
  unfold Matrix.IsHermitian.cfc
  rw [Unitary.conjStarAlgAut_apply, Unitary.conjStarAlgAut_apply,
    ← Matrix.sub_mul, ← Matrix.mul_sub, Matrix.diagonal_sub]
  congr 2
  congr 1
  ext k
  simp only [Pi.sub_apply, Function.comp_def, RCLike.ofReal_eq_complex_ofReal]
  rw [← Complex.ofReal_sub, h2]
