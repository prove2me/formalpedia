-- Prove2me | solution 1 for RefractedLevy2010.Bridges.mittagLefflerLaplaceTerms
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T14:02:29.627816+00:00
-- url     : https://prove2.me/submissions/c6e8eaa2-9e92-45d1-9aca-8ee23388b451

import Mathlib

open MeasureTheory Set Real
open scoped Topology
noncomputable section

theorem solution (β c θ : ℝ) (hβ : 0 < β) (hθ : 0 < θ) (n : ℕ) :
    let f (t : ℝ) := exp (-θ*t)*((-c*t^β)^n / Gamma (β*(n:ℝ)+1))
    IntegrableOn f (Ioi 0) ∧
    (∫ t in Ioi (0 : ℝ), f t) = θ⁻¹*((-c)/θ^β)^n ∧
    (∫ t in Ioi (0 : ℝ), ‖f t‖) = θ⁻¹*(|c|/θ^β)^n := by
  intro f
  let b := β*(n:ℝ)
  let C := (-c)^n/Gamma (b+1)
  let g (t : ℝ) := t^b*exp (-θ*t)
  have hb : 0 ≤ b := mul_nonneg hβ.le (Nat.cast_nonneg n)
  have hg : IntegrableOn g (Ioi 0) := by
    have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := b) (b := θ)
      (by linarith : -1 < b) zero_lt_one hθ
    simpa only [g,Real.rpow_one] using h
  have hE (t : ℝ) (ht : t ∈ Ioi (0:ℝ)) : f t = C*g t := by
    dsimp only [f,C,g,b]
    rw [mul_pow,Real.rpow_mul ht.le,Real.rpow_natCast,neg_mul]
    ring
  have hAE : f =ᵐ[volume.restrict (Ioi (0:ℝ))] fun t => C*g t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi (μ := volume)] with t ht
    exact hE t ht
  have hI : (∫ t in Ioi (0:ℝ),g t) = θ ^ (-(b+1))*Gamma (b+1) := by
    have h := integral_rpow_mul_exp_neg_mul_rpow (p := 1) (q := b) (b := θ)
      zero_lt_one (by linarith : -1 < b) hθ
    simpa only [g,div_one,one_div_one,mul_one,Real.rpow_one] using h
  have hTheta : θ ^ (-(b+1)) = θ⁻¹ / (θ ^ β)^n := by
    rw [Real.rpow_neg hθ.le,Real.rpow_add hθ,Real.rpow_one]
    dsimp only [b]
    rw [Real.rpow_mul hθ.le,Real.rpow_natCast]
    ring
  have hG : 0 < Gamma (b+1) := Real.Gamma_pos_of_pos (by linarith)
  refine ⟨(hg.const_mul C).congr hAE.symm,?_,?_⟩
  · rw [integral_congr_ae hAE,integral_const_mul,hI,hTheta,div_pow]
    dsimp only [C]
    field_simp [hG.ne',hθ.ne', (Real.rpow_pos_of_pos hθ β).ne']
  · have h' : (fun t => ‖f t‖) =ᵐ[volume.restrict (Ioi (0:ℝ))] fun t => |C| * g t := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi (μ := volume)] with t ht
      have hgt : 0 ≤ g t :=
        mul_nonneg (Real.rpow_nonneg ht.le _) (Real.exp_pos _).le
      rw [hE t ht,Real.norm_eq_abs,abs_mul,abs_of_nonneg hgt]
    rw [integral_congr_ae h',integral_const_mul,hI,hTheta,div_pow]
    dsimp only [C]
    rw [abs_div,abs_pow,abs_neg,abs_of_pos hG]
    field_simp [hG.ne',hθ.ne', (Real.rpow_pos_of_pos hθ β).ne']
