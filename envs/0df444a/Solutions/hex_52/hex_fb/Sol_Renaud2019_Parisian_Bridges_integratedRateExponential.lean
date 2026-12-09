-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.integratedRateExponential
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T00:53:59.271376+00:00
-- url     : https://prove2.me/submissions/4fd36453-2d21-4fb7-8f27-33245f450215

import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

open MeasureTheory Set Filter
open scoped Topology NNReal
noncomputable section

theorem solution (T p : ℝ) (hT : 0 ≤ T) (hp : 0 ≤ p)
    (b : ℝ → ℝ) (hb : IntervalIntegrable b volume 0 T)
    (B : ℝ → ℝ) (hB0 : B 0 = 0)
    (hB : ∀ t ∈ Icc 0 T, 0 ≤ B t)
    (K : ℝ≥0) (hLip : LipschitzOnWith K (fun t => -p*B t) (Icc 0 T))
    (hD : ∀ᵐ t : ℝ, t ∈ Icc 0 T → HasDerivAt B (b t) t) :
    (∫ t in 0..T, p*b t*Real.exp (p*(B T-B t))) = Real.exp (p*B T)-1 := by
  let F (t : ℝ) := Real.exp (-p*B t)
  have he : LipschitzOnWith 1 Real.exp (Iic (0 : ℝ)) := by
    apply (convex_Iic (0 : ℝ)).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
      (f' := Real.exp)
    · intro t _
      exact (Real.hasDerivAt_exp t).hasDerivWithinAt
    · intro t ht
      rw [← NNReal.coe_le_coe, coe_nnnorm, Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg t)]
      exact Real.exp_le_one_iff.mpr ht
  have hmap : MapsTo (fun t => -p*B t) (Icc 0 T) (Iic (0 : ℝ)) := by
    intro t ht
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hp) (hB t ht)
  have hF : AbsolutelyContinuousOnInterval F 0 T := by
    apply LipschitzOnWith.absolutelyContinuousOnInterval (K := 1*K)
    rw [uIcc_of_le hT]
    exact he.comp hLip hmap
  have hi : ∫ t in 0..T, (-p*b t)*F t = F T - F 0 := by
    rw [← hF.integral_deriv_eq_sub]
    apply intervalIntegral.integral_congr_ae'
    · filter_upwards [hD] with t ht ht'
      have hmem : t ∈ Ioc 0 T := by simpa [uIoc_of_le hT] using ht'
      have hAt := ((ht (⟨hmem.1.le, hmem.2⟩ : t ∈ Icc 0 T)).const_mul (-p)).exp
      simpa [F, mul_comm] using hAt.deriv.symm
    · exact Eventually.of_forall (fun t ht => False.elim (not_lt_of_ge hT (ht.1.trans_le ht.2)))
  have hplus : (∫ t in 0..T, p*b t*F t) = 1-F T := by
    have heq : (fun t => (-p*b t)*F t) = fun t => -(p*b t*F t) := by
      funext t; ring
    rw [heq, intervalIntegral.integral_neg] at hi
    have h₀ : F 0 = 1 := by simp [F, hB0]
    linarith
  calc
    _ = ∫ t in 0..T, Real.exp (p*B T)*(p*b t*F t) := by
      apply intervalIntegral.integral_congr
      intro t _
      change p*b t*Real.exp (p*(B T-B t)) = Real.exp (p*B T)*(p*b t*F t)
      rw [show p*(B T-B t) = p*B T + -p*B t by ring, Real.exp_add]
      dsimp [F]
      ring
    _ = Real.exp (p*B T)*(1-F T) := by
      rw [intervalIntegral.integral_const_mul, hplus]
    _ = _ := by
      rw [mul_sub, mul_one]
      dsimp [F]
      rw [← Real.exp_add]
      simp
