-- Prove2me | solution 1 for DerivativeChainContinuation.certified_polynomial_signed_bounds
-- status  : ACCEPTED   (prove)
-- author  : @labuka
-- created : 2026-11-11T13:55:55.998477+00:00
-- url     : https://prove2.me/submissions/e1562123-604d-498a-9893-0720082280fe

import Mathlib
import Definitions.hex_fb.hex_6b.Def_DerivativeChainContinuation_BoundedOddError
import Definitions.hex_01.hex_1d.Def_DerivativeChainContinuation_CertifiedInverseGraph
import Definitions.hex_ca.hex_a7.Def_DerivativeChainContinuation_CertifiedOddPolynomial
import Definitions.hex_78.hex_54.Def_DerivativeChainContinuation_CertifiedPolynomialGraph
import Definitions.hex_68.hex_b9.Def_DerivativeChainPrivate_foundations
import Theorems.hex_75.hex_e6.Thm_DerivativeChainContinuation_bounded_odd_error_deriv
import Theorems.hex_66.hex_fb.Thm_DerivativeChainPrivate_analytic_error_coordinate_bounds
import Theorems.hex_67.hex_f5.Thm_DerivativeChainPrivate_inverse_error_coordinate_bounds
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


set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace DerivativeChainContinuation
open scoped BigOperators

theorem certified_polynomial_remainder_error (n : ℕ) (c : Fin (n+3) → ℝ)
    (W : ℂ → ℂ) (z : ℂ) :
    certifiedPolynomialRemainder c W z=(c (0:Fin (n+1)).succ.succ:ℂ)*z⁻¹+
      (certifiedOddPolynomial (fun i : Fin n => c i.succ.succ.succ) z⁻¹+
        oddHolomorphicError (certifiedGraphTail W (realPowerPolynomial c)) z⁻¹) := by
  rw [certified_polynomial_remainder_expansion,Fin.sum_univ_succ]
  simp only [Fin.val_zero,mul_zero,zero_add,pow_one,Fin.val_succ]
  unfold certifiedOddPolynomial
  have hs : (∑ i : Fin n,(c i.succ.succ.succ:ℂ)*z⁻¹^(2*(i.val+1)+1))=
      ∑ i : Fin n,(c i.succ.succ.succ:ℂ)*z⁻¹^(2*i.val+3) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [show 2*(i.val+1)+1=2*i.val+3 by omega]
  rw [hs]
  ring


end DerivativeChainContinuation


set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace DerivativeChainContinuation
open scoped BigOperators



theorem certified_odd_polynomial_derivative {n : ℕ} (c : Fin n → ℝ) (w : ℂ) :
    HasDerivAt (certifiedOddPolynomial c)
      (∑ i : Fin n,(c i:ℂ)*((2*i.val+3:ℕ):ℂ)*w^(2*i.val+2)) w := by
  apply HasDerivAt.fun_sum
  intro i _
  simpa only [show 2*i.val+3-1=2*i.val+2 by omega,mul_assoc] using
    (hasDerivAt_pow (2*i.val+3) w).const_mul (c i:ℂ)

theorem certified_odd_polynomial_derivative_bound {n : ℕ} (c : Fin n → ℝ)
    (R : ℝ) (w : ℂ) (hw : ‖w‖^2≤R) :
    ‖deriv (certifiedOddPolynomial c) w‖≤
      ∑ i : Fin n,|c i| *((2*i.val+3:ℕ):ℝ)*R^(i.val+1) := by
  rw [(certified_odd_polynomial_derivative c w).deriv]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro i _
  rw [norm_mul,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,Complex.norm_natCast]
  rw [show 2*i.val+2=2*(i.val+1) by omega,pow_mul]
  gcongr

theorem certified_odd_polynomial_axes {n : ℕ} (c : Fin n → ℝ) (x : ℝ) :
    (certifiedOddPolynomial c (x:ℂ)).im=0 ∧
      (certifiedOddPolynomial c (Complex.I*(x:ℂ))).re=0 := by
  have he (w : ℂ) : certifiedOddPolynomial c w=w^3*realPowerPolynomial c (w^2) := by
    unfold certifiedOddPolynomial realPowerPolynomial
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [← pow_mul,pow_add]
    ring
  have hr (u : ℝ) : realPowerPolynomial c (u:ℂ)=((∑ i : Fin n,c i*u^i.val:ℝ):ℂ) := by
    simp [realPowerPolynomial,← Complex.ofReal_pow]
  constructor
  · rw [he,show (x:ℂ)^2=((x^2:ℝ):ℂ) by norm_cast,hr]
    simp [← Complex.ofReal_pow]
  · rw [he,show (Complex.I*(x:ℂ))^2=((-x^2:ℝ):ℂ) by norm_num [mul_pow],hr]
    norm_num [mul_pow,Complex.I_pow_three,← Complex.ofReal_pow,Complex.mul_re,Complex.mul_im]

theorem certified_odd_polynomial_coordinates {n : ℕ} (c : Fin n → ℝ) (R δ : ℝ)
    (hb : (∑ i : Fin n,|c i| *((2*i.val+3:ℕ):ℝ)*R^(i.val+1))≤δ)
    (w : ℂ) (hw : ‖w‖^2≤R) :
    |(certifiedOddPolynomial c w).re|≤δ*|w.re| ∧
      |(certifiedOddPolynomial c w).im|≤δ*|w.im| := by
  apply DerivativeChainPrivate.analytic_error_coordinate_bounds (certifiedOddPolynomial c) R δ
    (fun v _ => (certified_odd_polynomial_derivative c v).differentiableAt)
    (fun v hv => (certified_odd_polynomial_derivative_bound c R v hv).trans hb)
    (fun x _ => certified_odd_polynomial_axes c x) w hw
end DerivativeChainContinuation

theorem solution (n : ℕ) (c : Fin (n+3) → ℝ)
    (W : ℂ → ℂ) (M δ : ℝ)
    (hhol : DifferentiableOn ℂ (certifiedGraphTail W (realPowerPolynomial c)) (Metric.ball 0 2))
    (hbound : ∀ t : ℂ,‖t‖<2 → ‖certifiedGraphTail W (realPowerPolynomial c) t‖≤M)
    (hreal : ∀ x : ℝ,|x|<2 → (certifiedGraphTail W (realPowerPolynomial c) (x:ℂ)).im=0)
    (hpoly : (∑ i : Fin n,|c i.succ.succ.succ| *((2*i.val+3:ℕ):ℝ)*(5/3:ℝ)^(i.val+1))≤δ)
    (z : ℂ) (hx : 0<z.re) (hy : 0<z.im) (hInv : ‖z⁻¹‖^2≤5/3) :
    let γ:=c (0:Fin (n+1)).succ.succ
    let D:=δ+28*M
    let U:=z.re^2+z.im^2
    (γ-D)/U≤(certifiedPolynomialRemainder c W z).re/z.re ∧
      (certifiedPolynomialRemainder c W z).re/z.re≤(γ+D)/U ∧
      -(γ+D)/U≤(certifiedPolynomialRemainder c W z).im/z.im ∧
      (certifiedPolynomialRemainder c W z).im/z.im≤-(γ-D)/U := by
  let H:=certifiedGraphTail W (realPowerPolynomial c)
  let E:=fun w : ℂ => certifiedOddPolynomial (fun i : Fin n => c i.succ.succ.succ) w+
    oddHolomorphicError H w
  have hp:=certified_odd_polynomial_coordinates (fun i : Fin n => c i.succ.succ.succ)
    (5/3) δ hpoly z⁻¹ hInv
  have hh:=bounded_odd_error_coordinates H M hhol hbound hreal z⁻¹ hInv
  have hE : |(E z⁻¹).re|≤(δ+28*M)*|(z⁻¹).re| ∧
      |(E z⁻¹).im|≤(δ+28*M)*|(z⁻¹).im| := by
    constructor
    · have ht:=abs_add_le (certifiedOddPolynomial (fun i : Fin n => c i.succ.succ.succ) z⁻¹).re
        (oddHolomorphicError H z⁻¹).re
      dsimp only [E]
      rw [Complex.add_re]
      nlinarith [hp.1,hh.1]
    · have ht:=abs_add_le (certifiedOddPolynomial (fun i : Fin n => c i.succ.succ.succ) z⁻¹).im
        (oddHolomorphicError H z⁻¹).im
      dsimp only [E]
      rw [Complex.add_im]
      nlinarith [hp.2,hh.2]
  have he:=DerivativeChainPrivate.inverse_error_coordinate_bounds E
    (c (0:Fin (n+1)).succ.succ) (δ+28*M) z hx hy hE
  rw [certified_polynomial_remainder_error]
  exact he
