-- Prove2me | solution 1 for Kyprianou.Ch05.laplaceTruncationAtInfinityV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T13:40:32.773665+00:00
-- url     : https://prove2.me/submissions/32e0c7c4-0f96-4d81-a10d-b229b5cfc764

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Tactic
import Definitions.hex_41.hex_9e.Def_Kyprianou_Ch05_RegularVariation
import Theorems.hex_8d.hex_92.Thm_Kyprianou_Ch05_exponentialTailIntegralBound
import Theorems.hex_72.hex_40.Thm_Kyprianou_Ch05_positiveLaplaceAntitoneSupported
import Theorems.hex_dc.hex_0c.Thm_Kyprianou_Ch05_finiteLaplaceCompactMass

open MeasureTheory Filter Set Kyprianou.Ch05
open scoped ENNReal NNReal Topology
set_option autoImplicit false

/-- The contribution above one is exponentially negligible relative to the
Laplace transform of a measure restricted to at most one, provided a
positive mass lies below one half. -/
theorem solution (U : Measure ℝ) (s : ℝ) (hs : 0 < s)
    (hS : U (Iio 0) = 0) (hF : positiveLaplace U s < ⊤)
    (hM : 0 < (U (Icc 0 (1/2 : ℝ))).toReal) :
    Tendsto (fun t : ℝ =>
      (positiveLaplace U t).toReal /
      (positiveLaplace (U.restrict (Iic 1)) t).toReal) atTop (nhds 1) := by
  let V := U.restrict (Iic (1 : ℝ))
  let m := (U (Icc 0 (1/2 : ℝ))).toReal
  let A := (positiveLaplace U s).toReal
  have hAf : 0 ≤ A := ENNReal.toReal_nonneg
  have hm : 0 < m := hM
  have hlim : Tendsto (fun t : ℝ => 1 + A / m * Real.exp (s - t/2))
      atTop (nhds 1) := by
    have ht : Tendsto (fun t : ℝ => s - t/2) atTop atBot := by
      apply tendsto_atBot.mpr
      intro b
      filter_upwards [eventually_ge_atTop (2*(s-b))] with t ht
      linarith
    have h := (Real.tendsto_exp_atBot.comp ht).const_mul (A/m)
    simpa using h.const_add 1
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
  · filter_upwards [eventually_ge_atTop s] with t ht
    have hUt : positiveLaplace U t < ⊤ :=
      (positiveLaplaceAntitoneSupported U hS ht).trans_lt hF
    have hVt : positiveLaplace V t < ⊤ := by
      apply lt_of_le_of_lt _ hUt
      exact lintegral_mono' Measure.restrict_le_self le_rfl
    have hlow : ENNReal.ofReal (Real.exp (-t/2)) * U (Icc 0 (1/2 : ℝ)) ≤
        positiveLaplace V t := by
      calc
        _ = ∫⁻ z in Icc 0 (1/2 : ℝ), ENNReal.ofReal (Real.exp (-t/2)) ∂U := by
          simp
        _ ≤ ∫⁻ z in Icc 0 (1/2 : ℝ), ENNReal.ofReal (Real.exp (-t*z)) ∂U := by
          apply lintegral_mono_ae
          filter_upwards [ae_restrict_mem measurableSet_Icc] with z hz
          exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by nlinarith [hz.2, le_trans hs.le ht]))
        _ ≤ positiveLaplace V t := lintegral_mono_set (fun z hz => le_trans hz.2 (by norm_num))
    have hpos : 0 < (positiveLaplace V t).toReal := by
      have h := ENNReal.toReal_mono hVt.ne hlow
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_nonneg _)] at h
      exact lt_of_lt_of_le (mul_pos (Real.exp_pos _) hm) h
    apply (le_div_iff₀ hpos).mpr
    simpa only [one_mul] using ENNReal.toReal_mono hUt.ne
      (show positiveLaplace V t ≤ positiveLaplace U t from
        lintegral_mono' Measure.restrict_le_self le_rfl)
  · filter_upwards [eventually_ge_atTop s] with t ht
    have hUt : positiveLaplace U t < ⊤ :=
      (positiveLaplaceAntitoneSupported U hS ht).trans_lt hF
    have hVt : positiveLaplace V t < ⊤ :=
      lt_of_le_of_lt (lintegral_mono' Measure.restrict_le_self le_rfl) hUt
    let T := ∫⁻ z in Ioi (1 : ℝ), ENNReal.ofReal (Real.exp (-t*z)) ∂U
    have hsplit : positiveLaplace V t + T = positiveLaplace U t := by
      simpa [positiveLaplace, V, T, compl_Iic] using
        (lintegral_add_compl (μ := U) (fun z : ℝ => ENNReal.ofReal (Real.exp (-t*z)))
          (measurableSet_Iic : MeasurableSet (Iic (1 : ℝ))))
    have hT : T < ⊤ := lt_of_le_of_lt (le_iff_exists_add.mpr ⟨positiveLaplace V t,
      by simpa [add_comm] using hsplit.symm⟩) hUt
    have hlow : Real.exp (-t/2)*m ≤ (positiveLaplace V t).toReal := by
      have h : ENNReal.ofReal (Real.exp (-t/2)) * U (Icc 0 (1/2 : ℝ)) ≤ positiveLaplace V t := by
        calc
          _ = ∫⁻ z in Icc 0 (1/2 : ℝ), ENNReal.ofReal (Real.exp (-t/2)) ∂U := by simp
          _ ≤ ∫⁻ z in Icc 0 (1/2 : ℝ), ENNReal.ofReal (Real.exp (-t*z)) ∂U := by
            apply lintegral_mono_ae
            filter_upwards [ae_restrict_mem measurableSet_Icc] with z hz
            exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by nlinarith [hz.2, le_trans hs.le ht]))
          _ ≤ positiveLaplace V t := lintegral_mono_set (fun z hz => le_trans hz.2 (by norm_num))
      simpa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_nonneg _), m] using
        ENNReal.toReal_mono hVt.ne h
    have hpos : 0 < (positiveLaplace V t).toReal :=
      lt_of_lt_of_le (mul_pos (Real.exp_pos _) hm) hlow
    have htail : T.toReal ≤ Real.exp (s-t)*A := by
      have h := ENNReal.toReal_mono
        (ENNReal.mul_ne_top (by simp) hF.ne)
        (exponentialTailIntegralBound U t s 1 ht)
      simpa [T, A, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_nonneg _), sub_eq_add_neg,
        add_comm] using h
    rw [← hsplit, ENNReal.toReal_add hVt.ne hT.ne]
    apply (div_le_iff₀ hpos).mpr
    have he : Real.exp (s-t/2)*Real.exp (-t/2) = Real.exp (s-t) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have haux : A/m*Real.exp (s-t/2)*(Real.exp (-t/2)*m) = Real.exp (s-t)*A := by
      calc
        _ = (A/m*m)*(Real.exp (s-t/2)*Real.exp (-t/2)) := by ring
        _ = _ := by rw [div_mul_cancel₀ _ hm.ne', he]; ring
    have hmul := mul_le_mul_of_nonneg_left hlow
      (mul_nonneg (div_nonneg hAf hm.le) (Real.exp_nonneg (s-t/2)))
    rw [haux] at hmul
    linarith
