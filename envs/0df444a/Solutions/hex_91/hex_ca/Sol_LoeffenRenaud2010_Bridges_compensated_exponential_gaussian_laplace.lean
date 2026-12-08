-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.compensated_exponential_gaussian_laplace
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T12:26:03.629065+00:00
-- url     : https://prove2.me/submissions/5d3d7d8e-f252-4517-bdec-530945504be1

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecificLimits.Normed

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false

theorem solution (σ θ : ℝ) (hθ : 0 ≤ θ) :
    (∀ n : ℝ, 0 < n →
      (σ^2*n^3/2)*(∫ y in Ioi (0 : ℝ),
        Real.exp (-n*y)*(Real.exp (-θ*y)-1+θ*y)) =
        (σ^2*θ^2/2)*(n/(n+θ))) ∧
    Tendsto (fun n : ℝ => (σ^2*n^3/2)*(∫ y in Ioi (0 : ℝ),
      Real.exp (-n*y)*(Real.exp (-θ*y)-1+θ*y))) atTop (𝓝 (σ^2*θ^2/2)) := by
  have E (a : ℝ) (ha : 0 < a) : (∫ y in Ioi (0 : ℝ), Real.exp (-a*y)) = a⁻¹ := by
    rw [integral_exp_mul_Ioi (neg_neg_of_pos ha)]
    simp [div_eq_mul_inv]
  have A (a : ℝ) (ha : 0 < a) :
      IntegrableOn (fun y => y*Real.exp (-a*y)) (Ioi 0) := by
    simpa only [Real.rpow_one] using
      (integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := 1) (b := a)
        (by norm_num) (by norm_num) ha)
  have J (a : ℝ) (ha : 0 < a) : (∫ y in Ioi (0 : ℝ), y*Real.exp (-a*y)) = (a^2)⁻¹ := by
    have H := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 2) (r := a) (by norm_num) ha
    rw [show (2 : ℝ)-1=1 by norm_num] at H
    have hg : Real.Gamma 2 = 1 := by simpa using Real.Gamma_nat_eq_factorial 1
    simpa [Real.rpow_one,Real.rpow_natCast,hg,div_eq_mul_inv,inv_pow] using H
  have HF (n : ℝ) (hn : 0 < n) :
      (σ^2*n^3/2)*(∫ y in Ioi (0 : ℝ), Real.exp (-n*y)*(Real.exp (-θ*y)-1+θ*y)) =
        (σ^2*θ^2/2)*(n/(n+θ)) := by
    have Hn : IntegrableOn (fun y => Real.exp (-n*y)) (Ioi 0) :=
      integrableOn_exp_mul_Ioi (neg_neg_of_pos hn) 0
    have hnθ : 0 < n+θ := by linarith
    have Hnθ : IntegrableOn (fun y => Real.exp (-(n+θ)*y)) (Ioi 0) :=
      integrableOn_exp_mul_Ioi (neg_neg_of_pos hnθ) 0
    have he (y : ℝ) : Real.exp (-n*y)*(Real.exp (-θ*y)-1+θ*y) =
        Real.exp (-(n+θ)*y)-Real.exp (-n*y)+θ*(y*Real.exp (-n*y)) := by
      rw [show -(n+θ)*y = -n*y+-θ*y by ring,Real.exp_add]
      ring
    simp_rw [he]
    rw [integral_add (f := fun y => Real.exp (-(n+θ)*y)-Real.exp (-n*y))
      (g := fun y => θ*(y*Real.exp (-n*y))) (Hnθ.sub Hn) ((A n hn).const_mul θ),
      integral_sub (f := fun y => Real.exp (-(n+θ)*y)) (g := fun y => Real.exp (-n*y)) Hnθ Hn,
      integral_const_mul,E n hn,E (n+θ) hnθ,J n hn]
    field_simp [hn.ne',hnθ.ne'] <;> ring
  refine ⟨HF,?_⟩
  have hAt : Tendsto (fun n : ℝ => n+θ) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop (b-θ)] with n hn
    change b-θ ≤ n at hn
    linarith
  have hdiv : Tendsto (fun n : ℝ => θ/(n+θ)) atTop (𝓝 0) := hAt.const_div_atTop θ
  have hRatio : Tendsto (fun n : ℝ => n/(n+θ)) atTop (𝓝 1) := by
    have H := hdiv.const_sub (1 : ℝ)
    simp only [sub_zero] at H
    apply H.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with n hn
    have hnθ : 0 < n+θ := by linarith
    field_simp [hnθ.ne'] <;> ring
  have H := hRatio.const_mul (σ^2*θ^2/2)
  simp only [mul_one] at H
  exact H.congr' ((eventually_gt_atTop (0 : ℝ)).mono (fun n hn => (HF n hn).symm))
