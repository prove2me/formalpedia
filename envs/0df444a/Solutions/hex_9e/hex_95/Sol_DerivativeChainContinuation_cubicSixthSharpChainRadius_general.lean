-- Prove2me | solution 1 for DerivativeChainContinuation.cubicSixthSharpChainRadius_general
-- status  : ACCEPTED   (prove)
-- author  : @labuka
-- created : 2026-11-11T14:39:25.077767+00:00
-- url     : https://prove2.me/submissions/134ad5b1-0d9d-498d-8c4b-1fd467bfb756

import Mathlib
import Definitions.hex_68.hex_b9.Def_DerivativeChainPrivate_foundations
import Theorems.hex_e9.hex_11.Thm_DerivativeChainContinuation_cubicSixthSharpChainRadius
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open Polynomial DerivativeChainPrivate MeasureTheory Set Filter
namespace DerivativeChainContinuation
end DerivativeChainContinuation
open DerivativeChainContinuation
open scoped Topology BigOperators


theorem solution
    (q : Polynomial ℂ) (hdeg : q.natDegree = 3)
    (o : ℂ) (R : ℝ) (hR : 0 ≤ R) (hbound : ∀ x : ℂ, q.eval x = 0 → ‖x-o‖ ≤ R) :
    ∃ (z : Fin 18 → ℂ) (a b : ℂ),
      (∀ i, (derivative^[18-(i.val+1)] (q^6)).eval (z i) = 0) ∧
      z 0 = q.roots.sum/3 ∧ (∀ i : Fin 18, 12 ≤ i.val → z i = z 17) ∧ q.eval (z 17) = 0 ∧
      ‖a‖ = 1 ∧ ‖b‖ = 1 ∧ (a*starRingEnd ℂ b).re = 0 ∧
      Monotone (fun i => (a*z i).re) ∧ Monotone (fun i => (b*z i).re) ∧
      chainCost z ≤ ((1+Real.sqrt 10)/3)*R := by
  have hq0 : q ≠ 0 := by
    intro h
    rw [h,natDegree_zero] at hdeg
    norm_num at hdeg
  let c := q.leadingCoeff
  have hc : c ≠ 0 := leadingCoeff_ne_zero.mpr hq0
  let p : Polynomial ℂ := q*C c⁻¹
  have hp : p.Monic := monic_mul_leadingCoeff_inv hq0
  have hpdeg : p.natDegree = 3 := by
    dsimp only [p]
    rw [natDegree_mul_C (inv_ne_zero hc),hdeg]
  have hpbound (x : ℂ) (hx : p.eval x = 0) : ‖x-o‖ ≤ R := by
    apply hbound x
    change (q*C c⁻¹).eval x = 0 at hx
    rw [eval_mul,eval_C] at hx
    exact (mul_eq_zero.mp hx).resolve_right (inv_ne_zero hc)
  have hscale : C c*p = q := by
    dsimp only [p]
    calc
      _ = q*(C c*C c⁻¹) := by ring
      _ = q := by rw [←C_mul,mul_inv_cancel₀ hc]; simp
  have hpower : q^6 = C (c^6)*p^6 := by rw [←hscale,mul_pow,←C_pow]
  have hroots : p.roots = q.roots := by
    dsimp only [p]
    rw [mul_comm,roots_C_mul q (inv_ne_zero hc)]
  obtain ⟨z,a,b,hz,hstart,htail,hend,ha,hb,hab,hmA,hmB,hcost⟩ :=
    cubicSixthSharpChainRadius p hp hpdeg o R hR hpbound
  refine ⟨z,a,b,?_,?_,htail,?_,ha,hb,hab,hmA,hmB,hcost⟩
  · intro i
    rw [hpower,iterate_derivative_C_mul,eval_mul,eval_C,hz i,mul_zero]
  · rw [hroots] at hstart
    exact hstart
  · rw [←hscale,eval_mul,eval_C,hend,mul_zero]
