-- Prove2me | solution 1 for GlobalTheory.det_add_X_smul_first_variation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T02:21:25.433198+00:00
-- url     : https://prove2.me/submissions/508799ba-81fb-4b79-aa78-8a0a18647c83

import Mathlib
import Definitions.hex_13.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TraceAdjugateMulEqSumPermRing
import Theorems.hex_0d.hex_ba.Thm_GlobalTheory_trace_adjugate_mul_eq_sum_perm_ring

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped BigOperators
open Polynomial Matrix
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution : ∀ (A : Type) [CommRing A] (n : Type) [Fintype n]
    [DecidableEq n] (M₀ N : Matrix n n A), ∃ p : Polynomial A,
    (M₀.map Polynomial.C + (Polynomial.X : Polynomial A) • N.map Polynomial.C).det =
      Polynomial.C M₀.det + Polynomial.X * Polynomial.C (M₀.adjugate * N).trace +
        Polynomial.X ^ 2 * p := by
  intro A _ n _ _ M₀ N
  set P := (M₀.map C + (X : A[X]) • N.map C).det with hP
  refine ⟨P.divX.divX, ?_⟩
  have h0 : P.coeff 0 = M₀.det := by
    rw [coeff_zero_eq_eval_zero, hP, ← coe_evalRingHom, RingHom.map_det]
    congr 1
    ext i j
    simp
  have h1 : P.coeff 1 = (M₀.adjugate * N).trace := by
    have hd : P.coeff 1 = (derivative P).eval 0 := by
      rw [← coeff_zero_eq_eval_zero, coeff_derivative]
      simp
    rw [hd, trace_adjugate_mul_eq_sum_perm_ring, hP, det_apply']
    simp [derivative_prod_finset, eval_finsetSum, eval_prod, Finset.mul_sum]
  have e1 := divX_mul_X_add P
  have e2 := divX_mul_X_add P.divX
  rw [coeff_divX, zero_add] at e2
  rw [← h0, ← h1]
  linear_combination -e1 - X * e2
end GlobalTheory
