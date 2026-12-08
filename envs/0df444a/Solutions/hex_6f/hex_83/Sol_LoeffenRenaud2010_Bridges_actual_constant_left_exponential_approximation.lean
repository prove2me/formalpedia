-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.actual_constant_left_exponential_approximation
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T15:48:42.095915+00:00
-- url     : https://prove2.me/submissions/f7da8a28-0b6f-45ed-a688-60c039e3dae4

import Theorems.hex_aa.hex_0a.Thm_LoeffenRenaud2010_Bridges_constant_left_log_transform
import Theorems.hex_86.hex_90.Thm_LoeffenRenaud2010_Bridges_polynomial_uniform_C2_approximation
import Theorems.hex_98.hex_0d.Thm_LoeffenRenaud2010_Bridges_exponential_pullback_C2_bounds
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Set Polynomial
open scoped Polynomial ContDiff BigOperators
set_option autoImplicit false

theorem solution (w : ℝ → ℝ) (L S B ε : ℝ)
    (hC : ContDiff ℝ 2 w) (hN : ∀ t ≤ -L, w t = S) (hε : 0 < ε) :
    ∃ (N : ℕ) (c : ℕ → ℝ),
      let f := fun z => ∑ i ∈ Finset.range N, c i * Real.exp ((i : ℝ)*z)
      ContDiff ℝ 2 f ∧ ∀ z ≤ B, |f z-w z| ≤ ε ∧
        |deriv f z-deriv w z| ≤ ε ∧ |deriv (deriv f) z-deriv (deriv w) z| ≤ ε := by
  obtain ⟨g,hg,hgw⟩ :=
    LoeffenRenaud2010.Bridges.constant_left_log_transform w L S hC hN
  let R := Real.exp B
  have hR : 0 < R := Real.exp_pos _
  let δ := ε/(1+2*R^2)
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hδeq : δ*(1+2*R^2)=ε := by
    exact div_mul_cancel₀ _ (show (1+2*R^2) ≠ 0 by positivity)
  obtain ⟨p,h₂,h₁,h₀⟩ :=
    LoeffenRenaud2010.Bridges.polynomial_uniform_C2_approximation g R δ hR.le hδ hg
  have hp : ContDiff ℝ 2 (fun t : ℝ => p.eval t) := by
    simpa only [Polynomial.coe_aeval_eq_eval] using
      (Polynomial.contDiff_aeval p (2 : ℕ∞ω) : ContDiff ℝ 2 (fun t : ℝ => aeval t p))
  have h₁' (t : ℝ) (ht : t ∈ Icc 0 R) : |deriv (fun z => p.eval z) t-deriv g t| ≤ δ*R := by
    rw [p.deriv]
    exact h₁ t ht
  have h₂' (t : ℝ) (ht : t ∈ Icc 0 R) :
      |deriv (deriv (fun z => p.eval z)) t-deriv (deriv g) t| ≤ δ := by
    rw [show deriv (fun z => p.eval z)=(fun z => p.derivative.eval z) from _root_.funext (fun z => p.deriv (x := z)),p.derivative.deriv]
    exact h₂ t ht
  have H := LoeffenRenaud2010.Bridges.exponential_pullback_C2_bounds
    (fun z => p.eval z) g hp hg B (δ*R^2) (δ*R) δ h₀ h₁' h₂'
  let f := fun z => ∑ i ∈ Finset.range (p.natDegree+1), p.coeff i*Real.exp ((i:ℝ)*z)
  have hF : f = fun z => p.eval (Real.exp z) := by
    funext z
    dsimp [f]
    rw [Polynomial.eval_eq_sum_range]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Real.exp_nat_mul]
  have hw : w = fun z => g (Real.exp z) := funext (fun z => (hgw z).symm)
  refine ⟨p.natDegree+1,p.coeff,?_ ,?_⟩
  · change ContDiff ℝ 2 f
    rw [hF]
    exact hp.comp Real.contDiff_exp
  · change ∀ z ≤ B, |f z-w z| ≤ ε ∧ |deriv f z-deriv w z| ≤ ε ∧ |deriv (deriv f) z-deriv (deriv w) z| ≤ ε
    intro z hz
    obtain ⟨h0,h1,h2⟩ := H z hz
    have hlim0 : δ*R^2 ≤ ε := by nlinarith [mul_nonneg hδ.le (sq_nonneg R)]
    have hlim1 : δ*R*R ≤ ε := by nlinarith
    have hlim2 : δ*R^2+δ*R*R ≤ ε := by nlinarith
    rw [hF,hw]
    exact ⟨h0.trans hlim0,h1.trans hlim1,h2.trans hlim2⟩
