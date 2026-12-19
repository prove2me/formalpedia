-- Prove2me | solution 1 for DerivativeChainContinuation.certified_polynomial_weighted_corrections
-- status  : ACCEPTED   (prove)
-- author  : @labuka
-- created : 2026-11-11T13:55:57.055072+00:00
-- url     : https://prove2.me/submissions/6d67330d-f831-4100-bb24-d0168982df65

import Mathlib
import Definitions.hex_fb.hex_6b.Def_DerivativeChainContinuation_BoundedOddError
import Definitions.hex_01.hex_1d.Def_DerivativeChainContinuation_CertifiedInverseGraph
import Definitions.hex_78.hex_54.Def_DerivativeChainContinuation_CertifiedPolynomialGraph
import Definitions.hex_68.hex_b9.Def_DerivativeChainPrivate_foundations
import Theorems.hex_75.hex_e6.Thm_DerivativeChainContinuation_bounded_odd_error_deriv
import Theorems.hex_66.hex_fb.Thm_DerivativeChainPrivate_analytic_error_coordinate_bounds
import Theorems.hex_67.hex_f5.Thm_DerivativeChainPrivate_inverse_error_coordinate_bounds
import Theorems.hex_5a.hex_dd.Thm_DerivativeChainPrivate_inverse_odd_sum_bounds
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open Polynomial DerivativeChainPrivate MeasureTheory Set Filter
namespace DerivativeChainContinuation
end DerivativeChainContinuation
open DerivativeChainContinuation
open scoped Topology BigOperators


set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace DerivativeChainContinuation





theorem bounded_odd_error_differentiable (H : ℂ → ℂ)
    (hH : DifferentiableOn ℂ H (Metric.ball 0 2)) (w : ℂ) (hw : ‖w‖ ≤ 7/5) :
    DifferentiableAt ℂ (oddHolomorphicError H) w := by
  have ht : w^2 ∈ Metric.ball (0:ℂ) 2 := by
    rw [Metric.mem_ball,dist_zero_right,norm_pow]
    nlinarith [norm_nonneg w]
  exact differentiableAt_id.mul
    ((hH.differentiableAt (Metric.isOpen_ball.mem_nhds ht)).comp w (differentiableAt_id.pow 2))



theorem bounded_odd_error_axes (H : ℂ → ℂ)
    (hH : ∀ x : ℝ,|x| < 2 → (H (x:ℂ)).im=0) (x : ℝ) (hx : x^2 ≤ 5/3) :
    (oddHolomorphicError H (x:ℂ)).im=0 ∧
      (oddHolomorphicError H (Complex.I*(x:ℂ))).re=0 := by
  have hpos := hH (x^2) (by rw [abs_of_nonneg (sq_nonneg x)]; linarith)
  have hneg := hH (-x^2) (by rw [abs_neg,abs_of_nonneg (sq_nonneg x)]; linarith)
  simp only [Complex.ofReal_pow,Complex.ofReal_neg] at hpos hneg
  constructor
  · dsimp [oddHolomorphicError]
    rw [← Complex.ofReal_pow]
    simp [Complex.mul_im,hpos]
  · dsimp [oddHolomorphicError]
    rw [show (Complex.I*(x:ℂ))^2 = ((-x^2:ℝ):ℂ) by norm_num [mul_pow]]
    simp [Complex.mul_re,Complex.mul_im,hneg]

theorem bounded_odd_error_coordinates (H : ℂ → ℂ) (M : ℝ)
    (hhol : DifferentiableOn ℂ H (Metric.ball 0 2))
    (hH : ∀ t : ℂ,‖t‖ < 2 → ‖H t‖ ≤ M)
    (hreal : ∀ x : ℝ,|x| < 2 → (H (x:ℂ)).im=0)
    (w : ℂ) (hw : ‖w‖^2 ≤ 5/3) :
    |(oddHolomorphicError H w).re| ≤ 28*M*|w.re| ∧
      |(oddHolomorphicError H w).im| ≤ 28*M*|w.im| := by
  apply DerivativeChainPrivate.analytic_error_coordinate_bounds (oddHolomorphicError H) (5/3) (28*M)
    (fun v hv => bounded_odd_error_differentiable H hhol v (by nlinarith [norm_nonneg v]))
    (bounded_odd_error_deriv H M hhol hH) (bounded_odd_error_axes H hreal) w hw
end DerivativeChainContinuation


set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace DerivativeChainContinuation
open scoped BigOperators













theorem certified_polynomial_remainder_expansion (n : ℕ) (c : Fin (n+2) → ℝ)
    (W : ℂ → ℂ) (z : ℂ) :
    certifiedPolynomialRemainder c W z=
      (∑ i : Fin n,(c i.succ.succ:ℂ)*z⁻¹^(2*i.val+1))+
      oddHolomorphicError (certifiedGraphTail W (realPowerPolynomial c)) z⁻¹ := by
  unfold certifiedPolynomialRemainder realPowerPolynomial oddHolomorphicError
  rw [mul_add,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [← pow_mul,pow_succ]
  ring
end DerivativeChainContinuation

theorem solution (n : ℕ) (c : Fin (n+2) → ℝ)
    (W : ℂ → ℂ) (M T : ℝ) (hM : 0≤M) (hT : 3/5≤T)
    (hhol : DifferentiableOn ℂ (certifiedGraphTail W (realPowerPolynomial c)) (Metric.ball 0 2))
    (hbound : ∀ t : ℂ,‖t‖<2 → ‖certifiedGraphTail W (realPowerPolynomial c) t‖≤M)
    (hreal : ∀ x : ℝ,|x|<2 → (certifiedGraphTail W (realPowerPolynomial c) (x:ℂ)).im=0)
    (z : ℂ) (hx : 0<z.re) (hy : 0<z.im) (hX : T≤z.re^2) :
    (certifiedPolynomialRemainder c W z).re/z.re≤
      (∑ i : Fin n,|c i.succ.succ| *(T⁻¹)^(i.val+1))+28*M/T ∧
    (3*((certifiedPolynomialRemainder c W z).re/z.re)-
      (certifiedPolynomialRemainder c W z).im/z.im)/2≤
      (∑ i : Fin n,|c i.succ.succ| *(i.val+2:ℝ)*(T⁻¹)^(i.val+1))+56*M/T := by
  let H:=certifiedGraphTail W (realPowerPolynomial c)
  let E:=∑ i : Fin n,(c i.succ.succ:ℂ)*(z⁻¹)^(2*i.val+1)
  let C:=fun e : ℂ => (3*(e.re/z.re)-e.im/z.im)/2
  have hTpos : 0<T := by linarith
  obtain ⟨hFA,hFC⟩:=DerivativeChainPrivate.inverse_odd_sum_bounds
    (fun i : Fin n => c i.succ.succ) (fun i : Fin n => i.val) T hTpos z hx hy hX
  have hU : T≤z.re^2+z.im^2 := by nlinarith [sq_nonneg z.im]
  have hInv : ‖z⁻¹‖^2≤5/3 := by
    rw [norm_inv,inv_pow,Complex.sq_norm,Complex.normSq_apply]
    apply (inv_le_comm₀ (by positivity) (by norm_num)).mpr
    norm_num
    linarith
  have he:=bounded_odd_error_coordinates H M hhol hbound hreal z⁻¹ hInv
  obtain ⟨_,hA,hB,_⟩:=DerivativeChainPrivate.inverse_error_coordinate_bounds
    (oddHolomorphicError H) 0 (28*M) z hx hy he
  simp only [Complex.ofReal_zero,zero_mul,zero_add] at hA hB
  rw [neg_div] at hB
  have hb : 28*M/(z.re^2+z.im^2)≤28*M/T :=
    div_le_div_of_nonneg_left (by positivity) hTpos hU
  have hTA : (oddHolomorphicError H z⁻¹).re/z.re≤28*M/T := by simpa using hA.trans hb
  have hTC : C (oddHolomorphicError H z⁻¹)≤56*M/T := by
    calc
      _≤2*(28*M/T) := by dsimp [C]; linarith
      _=56*M/T := by ring
  have hFA' : E.re/z.re≤∑ i : Fin n,|c i.succ.succ| *(T⁻¹)^(i.val+1) :=
    (le_abs_self _).trans hFA
  have hFC' : C E≤∑ i : Fin n,|c i.succ.succ| *(i.val+2:ℝ)*(T⁻¹)^(i.val+1) :=
    (le_abs_self _).trans hFC
  rw [certified_polynomial_remainder_expansion]
  constructor
  · simpa only [Complex.add_re,add_div] using add_le_add hFA' hTA
  · have hCadd : C (E+oddHolomorphicError H z⁻¹)=C E+C (oddHolomorphicError H z⁻¹) := by
      simp only [C,Complex.add_re,Complex.add_im,add_div]
      ring
    change C (E+oddHolomorphicError H z⁻¹)≤_
    rw [hCadd]
    exact add_le_add hFC' hTC
