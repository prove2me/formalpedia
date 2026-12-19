-- Prove2me | solution 1 for HermitianMat.negPart_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:14:38.322402+00:00
-- url     : https://prove2.me/submissions/7bcd1b01-73c0-47dd-ab05-86fc758a4952

import Definitions.hex_cb.hex_5a.Def_CVQKD_Compat_QuantumInfo

noncomputable section

section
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
open Matrix

/-! ### 1. OrderClosedTopology for RCLike under ComplexOrder -/

scoped[ComplexOrder] attribute [instance] RCLike.instOrderClosed

/-! ### 2. Partial traces and rank-one PSD matrices -/

namespace Matrix

variable {X Q I : Type*} [Fintype X] [Fintype Q] [Fintype I]

end Matrix

/-! ### 3. Unbundled MatrixMap and Complete Positivity (for FiniteTwirl) -/

namespace MatrixMap

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

end MatrixMap

/-! ### 4. HermitianMat structure, inner product, order, trace, posPart/negPart -/

namespace HermitianMat

variable {n : Type*} [Fintype n] [DecidableEq n]

private theorem cfc_nonneg (A : HermitianMat n ℂ) {f : ℝ → ℝ} (hf : ∀ x, 0 ≤ f x) :
    0 ≤ A.cfc f := by
  rw [zero_le_iff]
  change (A.H.cfc f).PosSemidef
  unfold Matrix.IsHermitian.cfc
  rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose]
  have hd : (Matrix.diagonal (RCLike.ofReal ∘ f ∘ A.H.eigenvalues : n → ℂ)).PosSemidef :=
    Matrix.posSemidef_diagonal_iff.mpr fun i => by
      simp only [Function.comp_def, RCLike.ofReal_eq_complex_ofReal]
      exact_mod_cast hf (A.H.eigenvalues i)
  exact hd.mul_mul_conjTranspose_same _
end HermitianMat
end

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

theorem solution (A : HermitianMat n ℂ) : 0 ≤ A⁻ :=
  cfc_nonneg A fun _ => le_max_right _ _
