-- Prove2me | solution 1 for GlobalTheory.TotalDegreeBounds.totalDegree_sum_X_mul_C_le
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T17:09:43.492584+00:00
-- url     : https://prove2.me/submissions/9dadf1f5-5194-4c89-a84d-a0f2d90987ec

import Mathlib
import Definitions.hex_91.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RangeShape
import Definitions.hex_39.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TotalDegreeSumXMulCLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.TotalDegreeBounds
open MvPolynomial

theorem solution {ι τ A : Type*} [Fintype ι] [CommSemiring A]
    (g : ι → τ) (a : ι → A) :
    (∑ l : ι, (X (g l) * C (a l) : MvPolynomial τ A)).totalDegree ≤ 1 := by
  classical
  refine (MvPolynomial.totalDegree_finset_sum _ _).trans (Finset.sup_le fun l _ => ?_)
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, add_zero]
  refine (MvPolynomial.totalDegree_monomial_le _ _).trans ?_
  simp
