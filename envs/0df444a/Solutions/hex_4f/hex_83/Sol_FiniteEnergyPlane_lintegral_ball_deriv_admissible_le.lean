-- Prove2me | solution 1 for FiniteEnergyPlane.lintegral_ball_deriv_admissible_le
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-04T22:23:24.89327+00:00
-- url     : https://prove2.me/submissions/f5d2fed4-cad6-418b-a6a6-1e6a268d5755

import Definitions.hex_8d.hex_39.Def_FiniteEnergyPlane_Setting
import Mathlib

open Set Metric Filter Topology MeasureTheory
open FiniteEnergyPlane

set_option autoImplicit false

namespace LFE_R

theorem main (φ : ℝ → ℝ) (hφ : Admissible φ) (K : ℝ) (hK : 0 ≤ K) :
    ∫⁻ z in ball (0 : ℂ) 1, ENNReal.ofReal (deriv φ (K * (‖z‖ ^ 2 - 1) / 2) * (K ^ 2 * ‖z‖ ^ 2)) ≤
      ENNReal.ofReal (2 * Real.pi * K) := by
  have hdiff : Differentiable ℝ φ := hφ.1.differentiable (by simp)
  have hcont : Continuous (deriv φ) := hφ.1.continuous_deriv (by simp)
  have hnn : ∀ x, 0 ≤ deriv φ x := fun x => hφ.2.1.deriv_nonneg
  set g : ℝ → ℝ := fun r => deriv φ (K * (r ^ 2 - 1) / 2) * (K ^ 2 * r ^ 2) with hgdef
  have hgc : Continuous g := by
    simp only [hgdef]; fun_prop
  set G : ℝ → ENNReal := (Ioo (0 : ℝ) 1).indicator (fun r => ENNReal.ofReal (r * g r)) with hGdef
  have hGm : Measurable G := by
    refine Measurable.indicator ?_ measurableSet_Ioo
    exact (by fun_prop : Continuous fun r => r * g r).measurable.ennreal_ofReal
  -- change to polar coordinates
  have hpolar : ∫⁻ z in ball (0 : ℂ) 1,
      ENNReal.ofReal (deriv φ (K * (‖z‖ ^ 2 - 1) / 2) * (K ^ 2 * ‖z‖ ^ 2)) =
      ∫⁻ p in polarCoord.target, G p.1 * 1 := by
    rw [← lintegral_indicator measurableSet_ball, ← Complex.lintegral_comp_polarCoord_symm]
    refine setLIntegral_congr_fun (by exact Complex.polarCoord.open_target.measurableSet) ?_
    intro p hp
    have hp1 : 0 < p.1 := hp.1
    have hn : ‖Complex.polarCoord.symm p‖ = p.1 := by
      rw [Complex.norm_polarCoord_symm, abs_of_pos hp1]
    simp only [hGdef, smul_eq_mul, mul_one, Set.indicator, mem_ball, dist_zero_right, hn,
      mem_Ioo, hp1, true_and]
    split_ifs
    · rw [← ENNReal.ofReal_mul hp1.le]
    · simp
  rw [hpolar, show polarCoord.target = Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi from rfl,
    Measure.volume_eq_prod, ← Measure.prod_restrict,
    lintegral_prod_mul hGm.aemeasurable aemeasurable_const]
  simp only [lintegral_const, Measure.restrict_apply, MeasurableSet.univ, univ_inter,
    Real.volume_Ioo, one_mul]
  -- the radial integral
  set h : ℝ → ℝ := fun r => K ^ 2 * r * deriv φ (K * (r ^ 2 - 1) / 2) with hhdef
  have hhc : Continuous h := by simp only [hhdef]; fun_prop
  have hrad : ∫⁻ r in Ioi (0 : ℝ), G r ≤ ENNReal.ofReal K := by
    calc ∫⁻ r in Ioi (0 : ℝ), G r ≤ ∫⁻ r, G r := setLIntegral_le_lintegral _ _
      _ = ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal (r * g r) := lintegral_indicator measurableSet_Ioo _
      _ ≤ ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal (h r) := by
          refine setLIntegral_mono hhc.measurable.ennreal_ofReal ?_
          intro r hr
          refine ENNReal.ofReal_le_ofReal ?_
          have h0 := hr.1
          have h1 := hr.2
          have hd := hnn (K * (r ^ 2 - 1) / 2)
          simp only [hgdef, hhdef]
          have : r * r ^ 2 ≤ r := by nlinarith
          nlinarith [mul_le_mul_of_nonneg_left this (mul_nonneg (sq_nonneg K) hd)]
      _ = ENNReal.ofReal (∫ r in Ioo (0 : ℝ) 1, h r) := by
          rw [ofReal_integral_eq_lintegral_ofReal]
          · exact (hhc.integrableOn_Icc (a := 0) (b := 1)).mono_set Ioo_subset_Icc_self
          · filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
            simp only [hhdef]
            have := hnn (K * (r ^ 2 - 1) / 2)
            have := hr.1
            positivity
      _ ≤ ENNReal.ofReal K := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
          have hF : ∀ x ∈ uIcc (0 : ℝ) 1,
              HasDerivAt (fun r => K * φ (K * (r ^ 2 - 1) / 2)) (h x) x := by
            intro x _
            have hin : HasDerivAt (fun r : ℝ => K * (r ^ 2 - 1) / 2) (K * x) x := by
              have := (((hasDerivAt_pow 2 x).sub_const 1).const_mul K).div_const 2
              exact this.congr_deriv (by norm_num; ring)
            have := ((hdiff _).hasDerivAt.comp x hin).const_mul K
            exact this.congr_deriv (by simp only [hhdef]; ring)
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
            (hhc.intervalIntegrable 0 1)]
          have a1 := (hφ.2.2 (K * ((1 : ℝ) ^ 2 - 1) / 2)).2
          have a2 := (hφ.2.2 (K * ((0 : ℝ) ^ 2 - 1) / 2)).1
          nlinarith [mul_le_mul_of_nonneg_left a1 hK, mul_nonneg hK a2]
  calc (∫⁻ r in Ioi (0 : ℝ), G r) * ENNReal.ofReal (Real.pi - -Real.pi)
      ≤ ENNReal.ofReal K * ENNReal.ofReal (Real.pi - -Real.pi) := by gcongr
    _ = ENNReal.ofReal (2 * Real.pi * K) := by
        rw [← ENNReal.ofReal_mul hK]; congr 1; ring

end LFE_R

open FiniteEnergyPlane

open Metric MeasureTheory

theorem solution (φ : ℝ → ℝ) (hφ : Admissible φ) (K : ℝ)
    (hK : 0 ≤ K) :
    ∫⁻ z in ball (0 : ℂ) 1, ENNReal.ofReal (deriv φ (K * (‖z‖ ^ 2 - 1) / 2) * (K ^ 2 * ‖z‖ ^ 2)) ≤
      ENNReal.ofReal (2 * Real.pi * K) :=
  LFE_R.main φ hφ K hK
