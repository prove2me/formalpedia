-- Prove2me | solution 1 for MatrixMap.conj_isCompletelyPositive
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:14:43.482589+00:00
-- url     : https://prove2.me/submissions/729ced9e-51fb-4b3f-a2f4-8e0813f5e3f2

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
open Matrix
/-! ### 1. OrderClosedTopology for RCLike under ComplexOrder -/
/-! ### 2. Partial traces and rank-one PSD matrices -/
/-! ### 3. Unbundled MatrixMap and Complete Positivity (for FiniteTwirl) -/
open MatrixMap
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

theorem solution (A : Matrix J I ℂ) :
    IsCompletelyPositive (conj A) := by
  intro k M hM
  let B : Matrix (Fin k × J) (Fin k × I) ℂ :=
    fun p q => if p.1 = q.1 then A p.2 q.2 else 0
  have heq : (fun (p q : Fin k × J) => conj A (fun a b => M (p.1, a) (q.1, b)) p.2 q.2) =
      B * M * Bᴴ := by
    ext ⟨r, j1⟩ ⟨s, j2⟩
    simp only [conj_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, B,
      Fintype.sum_prod_type]
    have h1 : ∀ (x : Fin k) (x1 : I),
        (∑ y : Fin k, ∑ i : I, (if r = y then A j1 i else 0) * M (y, i) (x, x1)) *
          star (if s = x then A j2 x1 else 0) =
        if s = x then (∑ i : I, A j1 i * M (r, i) (s, x1)) * star (A j2 x1) else 0 := by
      intro x x1
      by_cases hsx : s = x
      · subst hsx
        simp
      · simp [hsx]
    simp_rw [h1]
    simp
  rw [heq]
  exact hM.mul_mul_conjTranspose_same B
