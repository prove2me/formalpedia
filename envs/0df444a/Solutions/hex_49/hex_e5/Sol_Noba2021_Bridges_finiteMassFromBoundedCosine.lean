-- Prove2me | solution 1 for Noba2021.Bridges.finiteMassFromBoundedCosine
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T14:56:23.635592+00:00
-- url     : https://prove2.me/submissions/b4006d35-c8c4-4049-8ad4-37c7a7298bfe

import Theorems.hex_f5.hex_65.Thm_Noba2021_Bridges_cosineAverageTendstoOne
import Mathlib
open MeasureTheory Set Filter
open scoped ENNReal Topology
set_option autoImplicit false

theorem solution (ν : Measure ℝ) [SFinite ν] (h0 : ν {0} = 0)
    (C : ℝ) (hC : 0 ≤ C)
    (hf : ∀ t : ℝ, Integrable (fun z : ℝ => 1-Real.cos (t*z)) ν)
    (hB : ∀ t : ℝ, (∫ z, 1-Real.cos (t*z) ∂ν) ≤ C) :
    ν univ ≤ ENNReal.ofReal C := by
  let k (n : ℕ) := (n:ℝ)+1
  let W (n : ℕ) (t z : ℝ) := ENNReal.ofReal ((1-Real.cos (t*z))/k n)
  let A (n : ℕ) (z : ℝ) := ∫⁻ t in Ioc (0:ℝ) (k n), W n t z ∂volume
  have hw (n : ℕ) : Measurable (Function.uncurry (W n)) := by unfold Function.uncurry W; fun_prop
  have ha (n : ℕ) : Measurable (A n) := by
    have H : Measurable (fun p : ℝ × ℝ => W n p.2 p.1) := by unfold W; fun_prop
    exact H.lintegral_prod_right
  have hk (n : ℕ) : 0 < k n := by unfold k; positivity
  have haB (n : ℕ) : (∫⁻ z, A n z ∂ν) ≤ ENNReal.ofReal C := by
    change (∫⁻ z, ∫⁻ t in Ioc (0:ℝ) (k n), W n t z ∂volume ∂ν) ≤ _
    rw [← lintegral_lintegral_swap (μ:= volume.restrict (Ioc 0 (k n))) (ν:=ν) (hw n).aemeasurable]
    calc
      _ ≤ ∫⁻ _ in Ioc (0:ℝ) (k n), ENNReal.ofReal (C/k n) ∂volume := by
        apply lintegral_mono
        intro t
        have hI : Integrable (fun z : ℝ => (1-Real.cos (t*z))/k n) ν := (hf t).div_const _
        change (∫⁻ z, ENNReal.ofReal ((1-Real.cos (t*z))/k n) ∂ν) ≤ _
        rw [← ofReal_integral_eq_lintegral_ofReal hI
          (Eventually.of_forall (fun _ => div_nonneg (sub_nonneg.mpr (Real.cos_le_one _)) (hk n).le)),
          integral_div]
        exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (hB t) (hk n).le)
      _ = _ := by
        rw [lintegral_const, Measure.restrict_apply_univ,Real.volume_Ioc,sub_zero,
          ← ENNReal.ofReal_mul (div_nonneg hC (hk n).le),div_mul_cancel₀ _ (hk n).ne']
  have hz : ∀ᵐ z ∂ν, Tendsto (fun n => A n z) atTop (𝓝 1) := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp h0] with z hz
    exact Noba2021.Bridges.cosineAverageTendstoOne z hz
  have hh : (∫⁻ z, liminf (fun n => A n z) atTop ∂ν) = ν univ := by
    calc
      _ = ∫⁻ _ : ℝ, (1:ℝ≥0∞) ∂ν := lintegral_congr_ae (hz.mono fun _ h => h.liminf_eq)
      _ = _ := by rw [lintegral_const,one_mul]
  rw [← hh]
  exact (lintegral_liminf_le ha).trans
    (liminf_le_of_frequently_le' (Eventually.of_forall haB).frequently)
