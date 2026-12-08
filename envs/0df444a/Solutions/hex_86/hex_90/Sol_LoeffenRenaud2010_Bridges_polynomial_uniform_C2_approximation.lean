-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.polynomial_uniform_C2_approximation
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T15:26:23.714611+00:00
-- url     : https://prove2.me/submissions/b344fda6-4887-4774-8e86-e79ee3f83bfc

import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MeasureTheory Set Polynomial
open scoped Polynomial Interval
set_option autoImplicit false

private theorem primitivePolynomial (r : ℝ[X]) (k : ℝ) :
    ∃ p : ℝ[X], p.derivative=r ∧ p.eval 0=k := by
  let a := fun n : ℕ => monomial (n+1) (r.coeff n / ((n:ℝ)+1))
  refine ⟨C k + ∑ n ∈ r.support, a n, ?_, ?_⟩
  · rw [derivative_add,derivative_C,zero_add,derivative_sum]
    simp only [a,derivative_monomial_succ]
    have h (n : ℕ) : (n:ℝ)+1 ≠ 0 := by positivity
    simp_rw [div_mul_cancel₀ _ (h _)]
    exact sum_monomial_eq r
  · simp [eval_finset_sum,a,eval_monomial]

theorem solution (f : ℝ → ℝ) (B ε : ℝ) (hB : 0 ≤ B) (hε : 0 < ε)
    (hf : ContDiff ℝ 2 f) :
    ∃ p : ℝ[X],
      (∀ x ∈ Icc (0:ℝ) B, |(p.derivative.derivative).eval x-deriv (deriv f) x| ≤ ε) ∧
      (∀ x ∈ Icc (0:ℝ) B, |p.derivative.eval x-deriv f x| ≤ ε*B) ∧
      (∀ x ∈ Icc (0:ℝ) B, |p.eval x-f x| ≤ ε*B^2) := by
  have hd : ContDiff ℝ 1 (deriv f) := (show ContDiff ℝ (1+1) f by exact hf).deriv'
  have hc : Continuous (deriv (deriv f)) := hd.continuous_deriv_one
  obtain ⟨r,hr⟩ := exists_polynomial_near_of_continuousOn 0 B (deriv (deriv f)) hc.continuousOn ε hε
  obtain ⟨p₁,hp₁,h0₁⟩ := primitivePolynomial r (deriv f 0)
  obtain ⟨p,hp,h0⟩ := primitivePolynomial p₁ (f 0)
  refine ⟨p,?_ ,?_ ,?_⟩
  · rw [hp,hp₁]
    exact fun x hx => (hr x hx).le
  · rw [hp]
    intro x hx
    have hP : (∫ t in (0:ℝ)..x, r.eval t) = p₁.eval x - p₁.eval 0 := by
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ => hp₁ ▸ p₁.hasDerivAt t) (r.continuous.intervalIntegrable 0 x)
    have hF : (∫ t in (0:ℝ)..x, deriv (deriv f) t) = deriv f x - deriv f 0 :=
      intervalIntegral.integral_deriv_eq_sub
        (fun t _ => hd.differentiable (by norm_num) t) (hc.intervalIntegrable 0 x)
    have H := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := 0) (b := x) (C := ε) (f := fun t => r.eval t - deriv (deriv f) t)
      (fun t ht => by
        rw [uIoc_of_le hx.1] at ht
        rw [Real.norm_eq_abs]
        exact (hr t ⟨ht.1.le,ht.2.trans hx.2⟩).le)
    have hSub := intervalIntegral.integral_sub (μ := volume)
      (r.continuous.intervalIntegrable 0 x) (hc.intervalIntegrable 0 x)
    rw [hSub,hP,hF,h0₁,Real.norm_eq_abs,sub_zero,abs_of_nonneg hx.1] at H
    exact (by simpa only [sub_sub_sub_cancel_right] using H.trans (mul_le_mul_of_nonneg_left hx.2 hε.le))
  · intro x hx
    have h₁ (t : ℝ) (ht : t ∈ Icc (0:ℝ) B) : |p₁.eval t-deriv f t| ≤ ε*B := by
      have hP : (∫ z in (0:ℝ)..t, r.eval z) = p₁.eval t - p₁.eval 0 :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun z _ => hp₁ ▸ p₁.hasDerivAt z) (r.continuous.intervalIntegrable 0 t)
      have hF : (∫ z in (0:ℝ)..t, deriv (deriv f) z) = deriv f t - deriv f 0 :=
        intervalIntegral.integral_deriv_eq_sub
          (fun z _ => hd.differentiable (by norm_num) z) (hc.intervalIntegrable 0 t)
      have H := intervalIntegral.norm_integral_le_of_norm_le_const
        (a := 0) (b := t) (C := ε) (f := fun z => r.eval z - deriv (deriv f) z)
        (fun z hz => by
          rw [uIoc_of_le ht.1] at hz
          rw [Real.norm_eq_abs]
          exact (hr z ⟨hz.1.le,hz.2.trans ht.2⟩).le)
      rw [intervalIntegral.integral_sub (μ := volume) (r.continuous.intervalIntegrable 0 t) (hc.intervalIntegrable 0 t),
        hP,hF,h0₁,Real.norm_eq_abs,sub_zero,abs_of_nonneg ht.1] at H
      exact (by simpa only [sub_sub_sub_cancel_right] using H.trans (mul_le_mul_of_nonneg_left ht.2 hε.le))
    have hP : (∫ t in (0:ℝ)..x, p₁.eval t) = p.eval x-p.eval 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ => hp ▸ p.hasDerivAt t) (p₁.continuous.intervalIntegrable 0 x)
    have hf' := hf.continuous_deriv (by norm_num)
    have hF : (∫ t in (0:ℝ)..x, deriv f t)=f x-f 0 :=
      intervalIntegral.integral_deriv_eq_sub
        (fun t _ => hf.differentiable (by norm_num) t) (hf'.intervalIntegrable 0 x)
    have H := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := 0) (b := x) (C := ε*B) (f := fun t => p₁.eval t-deriv f t)
      (fun t ht => by
        rw [uIoc_of_le hx.1] at ht
        rw [Real.norm_eq_abs]
        exact h₁ t ⟨ht.1.le,ht.2.trans hx.2⟩)
    rw [intervalIntegral.integral_sub (μ := volume) (p₁.continuous.intervalIntegrable 0 x) (hf'.intervalIntegrable 0 x),
      hP,hF,h0,Real.norm_eq_abs,sub_zero,abs_of_nonneg hx.1,sub_sub_sub_cancel_right] at H
    exact H.trans ((mul_le_mul_of_nonneg_left hx.2 (mul_nonneg hε.le hB)).trans_eq (by ring))
