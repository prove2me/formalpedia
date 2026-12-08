-- Prove2me | solution 1 for Noba2018.Periodic.negativeCompensation
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T20:04:05.819347+00:00
-- url     : https://prove2.me/submissions/e1fac327-6408-46b5-8fc8-f63d5d83bb97

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

open MeasureTheory Set
noncomputable section
set_option autoImplicit false

/-- Elementary bounds and parameter monotonicity of the compensated
negative exponential. The linear normalization can be written as the
integral of its pointwise monotone bounded kernel. -/
theorem solution :
    (∀ y ≥ 0, 0 ≤ Real.exp (-y)-1+y ∧
      Real.exp (-y)-1+y ≤ y ∧ Real.exp (-y)-1+y ≤ y^2/2) ∧
    (∀ a ≥ 0, MonotoneOn (fun s : ℝ => (Real.exp (-s*a)-1+s*a)/s) (Ioi 0)) := by
  have hp (y : ℝ) : 0 ≤ Real.exp (-y)-1+y := by linarith [Real.add_one_le_exp (-y)]
  let F (y : ℝ) := y^2/2-(Real.exp (-y)-1+y)
  have hD (y : ℝ) : HasDerivAt F (Real.exp (-y)-1+y) y := by
    have H₁ : HasDerivAt (fun z : ℝ => z^2/2) y y := by
      have H := ((hasDerivAt_id y).pow 2).div_const 2
      have hh : (2:ℝ)*y^(2-1)*1/2 = y := by ring
      have H' : HasDerivAt (fun z : ℝ => z^2/2) ((2:ℝ)*y^(2-1)*1/2) y := by
        simpa only [Pi.pow_apply,id_eq,Nat.cast_ofNat] using H
      exact (congrArg (fun c : ℝ => HasDerivAt (fun z : ℝ => z^2/2) c y) hh).mp H'
    have H₂ : HasDerivAt (fun z : ℝ => Real.exp (-z)-1+z) (-Real.exp (-y)+1) y := by
      simpa only [id_eq,mul_neg,neg_mul,mul_one,Pi.neg_apply,Pi.add_def] using
        ((((hasDerivAt_id y).neg).exp).sub_const 1).add (hasDerivAt_id y)
    have hc : y-(-Real.exp (-y)+1) = Real.exp (-y)-1+y := by ring
    rw [← hc]
    exact H₁.sub H₂
  have hM : MonotoneOn F (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x _ => (hD x).continuousAt.continuousWithinAt) ?_ ?_
    · exact fun x _ => (hD x).differentiableAt.differentiableWithinAt
    · intro y _
      rw [(hD y).deriv]
      exact hp y
  have h0 : F 0 = 0 := by norm_num [F]
  refine ⟨?_,?_⟩
  · intro y hy
    refine ⟨hp y,by linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr hy)],?_⟩
    have h := hM (mem_Ici.mpr le_rfl) hy hy
    rw [h0] at h
    linarith [show F y = y^2/2-(Real.exp (-y)-1+y) from rfl]
  · intro a ha s hs t ht hst
    have hs0 : 0 < s := hs
    have ht0 : 0 < t := ht
    let B (p u : ℝ) := 1-Real.exp (-p*u)
    have hB (p : ℝ) : Continuous (B p) := by unfold B; fun_prop
    have hEq (p : ℝ) (hp : 0 < p) :
        (Real.exp (-p*a)-1+p*a)/p = ∫ u in (0 : ℝ)..a,B p u := by
      let g (u : ℝ) := u+Real.exp (-p*u)/p
      have hgd (u : ℝ) : HasDerivAt g (B p u) u := by
        have hg := (hasDerivAt_id u).add ((((hasDerivAt_id u).const_mul (-p)).exp).div_const p)
        have hCoef : 1+Real.exp (-p*id u)*(-p*1)/p = B p u := by
          unfold B
          simp only [id_eq,mul_one]
          field_simp [hp.ne'] <;> ring
        rw [← hCoef]
        exact hg
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hgd u)
        ((hB p).intervalIntegrable 0 a)]
      simp only [g,mul_zero,Real.exp_zero,zero_add]
      field_simp [hp.ne'] <;> ring
    change (Real.exp (-s*a)-1+s*a)/s ≤ (Real.exp (-t*a)-1+t*a)/t
    rw [hEq s hs0,hEq t ht0]
    refine intervalIntegral.integral_mono_on ha ((hB s).intervalIntegrable 0 a)
      ((hB t).intervalIntegrable 0 a) ?_
    intro u hu
    unfold B
    exact sub_le_sub_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg hst) hu.1)) _

#print axioms solution
