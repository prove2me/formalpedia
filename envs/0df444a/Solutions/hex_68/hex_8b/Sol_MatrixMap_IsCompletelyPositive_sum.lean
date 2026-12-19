-- Prove2me | solution 1 for MatrixMap.IsCompletelyPositive_sum
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:14:42.253889+00:00
-- url     : https://prove2.me/submissions/2c9e29cd-8231-40d2-8b78-d9ed2850f6de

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

theorem solution {ι : Type*} [Fintype ι] (f : ι → MatrixMap I J ℂ)
    (hf : ∀ i, IsCompletelyPositive (f i)) :
    IsCompletelyPositive (∑ i, f i) := by
  intro k M hM
  have hsum : (fun (p q : Fin k × J) =>
      (∑ i, f i) (fun a b => M (p.1, a) (q.1, b)) p.2 q.2) =
      ∑ i, (fun (p q : Fin k × J) => f i (fun a b => M (p.1, a) (q.1, b)) p.2 q.2) := by
    ext p q
    simp [LinearMap.sum_apply, Matrix.sum_apply]
  rw [hsum]
  exact Finset.sum_induction _ (fun X : Matrix (Fin k × J) (Fin k × J) ℂ => X.PosSemidef)
    (fun _ _ ha hb => ha.add hb) Matrix.PosSemidef.zero (fun i _ => hf i k M hM)
