-- Prove2me | solution 1 for Noba2021.Bridges.classicalKilledKernelNonnegative
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T20:40:31.798386+00:00
-- url     : https://prove2.me/submissions/c3fc747a-daa1-4ab0-aaa6-e884542afe0f

import Theorems.hex_cf.hex_45.Thm_Noba2018_Periodic_two_sided_exit
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P F)
    (hL : Noba2018.Periodic.RiskModel L) (q r : ℝ) (hq : 0<q) (hr : 0<r)
    (W V : ℝ → ℝ) (hW : IsScaleFunction L q W) (hV : IsScaleFunction L (q+r) V)
    (hPos : ∀ t>0, 0<W t) (h0 : ∀ t≤0, W t=0)
    (a x y : ℝ) (hx : x∈Ioo 0 a) (hy : y∈Icc 0 a) :
    0≤W x*W (a-y)/W a-W (x-y) := by
  have ha : 0<a := hx.1.trans hx.2
  by_cases hxy : x≤y
  · rw [h0 (x-y) (sub_nonpos.mpr hxy),sub_zero]
    have hW' : 0≤W (a-y) := by
      rcases hy.2.eq_or_lt with h|h
      · rw [h,sub_self,h0 0 le_rfl]
      · exact (hPos _ (sub_pos.mpr h)).le
    exact div_nonneg (mul_nonneg (hPos _ hx.1).le hW') (hPos _ ha).le
  · have hyx : y<x := lt_of_not_ge hxy
    have hya : 0<a-y := sub_pos.mpr (hyx.trans hx.2)
    have hx' : x-y∈Icc 0 (a-y) := ⟨sub_nonneg.mpr hyx.le,sub_le_sub_right hx.2.le _⟩
    have hUpper := Noba2018.Periodic.two_sided_exit L hL q r hq hr W V hW hV
    have hOrder : twoSidedExitExpectationCorrected L q (a-y) (x-y) ≤
        twoSidedExitExpectationCorrected L q a x := by
      unfold twoSidedExitExpectationCorrected
      apply lintegral_mono
      intro ω
      rw [show (a-y)-(x-y)=a-x by ring]
      have hD : twoSidedExitDownTimeCorrected L (-(x-y)) ω ≤
          twoSidedExitDownTimeCorrected L (-x) ω := by
        unfold twoSidedExitDownTimeCorrected
        apply le_iInf
        intro t
        apply le_iInf
        intro ht
        exact iInf_le_of_le t (iInf_le_of_le (by linarith [hy.1] : L.X t ω < -(x-y)) le_rfl)
      dsimp only
      by_cases h : twoSidedExitUpTimeCorrected L (a-x) ω <
          twoSidedExitDownTimeCorrected L (-(x-y)) ω
      · rw [if_pos h,if_pos (h.trans_le hD)]
      · rw [if_neg h]; exact zero_le
    rw [(hUpper _ hya _ hx').1,(hUpper _ ha _ ⟨hx.1.le,hx.2.le⟩).1] at hOrder
    have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top hOrder
    rw [ENNReal.toReal_ofReal (div_nonneg (hPos _ (sub_pos.mpr hyx)).le (hPos _ hya).le),
      ENNReal.toReal_ofReal (div_nonneg (hPos _ hx.1).le (hPos _ ha).le)] at hh
    have h := (div_le_iff₀ (hPos _ hya)).mp hh
    apply sub_nonneg.mpr
    simpa only [div_eq_mul_inv,mul_assoc,mul_left_comm,mul_comm] using h
