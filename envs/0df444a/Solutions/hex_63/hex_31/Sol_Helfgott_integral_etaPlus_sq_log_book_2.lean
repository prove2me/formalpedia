-- Prove2me | solution 2 for Helfgott.integral_etaPlus_sq_log_book
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-05T11:53:48.115254+00:00
-- url     : https://prove2.me/submissions/aa7dfe15-c3c7-44aa-8e72-720bc15e2700

import Definitions.hex_16.hex_71.Def_Helfgott_EtaSqLogCore
import Definitions.hex_c9.hex_3e.Def_Helfgott_Smoothings
import Mathlib

open Real MeasureTheory
open scoped BigOperators Classical

theorem solution {x : ℝ} (hx : (1 : ℝ) ≤ x) :
    |(∫ t in Set.Ioi 0, Helfgott.etaPlus t ^ 2 * Real.log (x * t)) -
        (0.640206 * Real.log x - 0.021095)| ≤
      1.95e-6 * Real.log x + 5.3e-7 := by
  have hK : ∀ t : ℝ, Helfgott.bandLimitedMajorKernel 200 t =
      TernaryGoldbach.Helfgott.hH 200 t := by
    intro t
    unfold Helfgott.bandLimitedMajorKernel Helfgott.mellinConv
      TernaryGoldbach.Helfgott.hH
    apply MeasureTheory.integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi,
      (show ∀ᵐ w : ℝ ∂(volume.restrict (Set.Ioi 0)), w ≠ 1 by
        rw [ae_iff]
        simp)] with w hwpos hwne
    have e1 : Helfgott.majorKernel (t / w) = TernaryGoldbach.Helfgott.hBase (t / w) := by
      unfold Helfgott.majorKernel TernaryGoldbach.Helfgott.hBase
      by_cases h : t / w ∈ Set.Icc (0 : ℝ) 2 <;> simp [h]
    have hlog : Real.log w ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hwpos hwne
    have e2 : Helfgott.bandKernel 200 w = TernaryGoldbach.Helfgott.F 200 w := by
      unfold Helfgott.bandKernel TernaryGoldbach.Helfgott.F
      have h200 : (200 : ℝ) * Real.log w ≠ 0 := mul_ne_zero (by norm_num) hlog
      rw [Real.sinc_apply]
      simp [h200]
      field_simp [hlog, h200, Real.pi_ne_zero]
    rw [e1, e2]
  have hEta : Helfgott.etaPlus = TernaryGoldbach.Helfgott.etaPlus := by
    funext t
    unfold Helfgott.etaPlus TernaryGoldbach.Helfgott.etaPlus
    rw [hK t]
  rw [hEta]
  exact TernaryGoldbach.MajorArcs.integral_etaPlus_sq_log hx
