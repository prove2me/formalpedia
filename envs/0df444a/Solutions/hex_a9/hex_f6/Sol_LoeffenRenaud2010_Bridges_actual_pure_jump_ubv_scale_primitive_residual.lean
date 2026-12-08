-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.actual_pure_jump_ubv_scale_primitive_residual
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T12:01:32.134477+00:00
-- url     : https://prove2.me/submissions/d663e1dc-c1d8-4905-a977-d18cdf6d4605

import Theorems.hex_97.hex_d6.Thm_LoeffenRenaud2010_Bridges_actual_finite_mean_integrable_and_unbounded_standing
import Theorems.hex_1e.hex_d1.Thm_LoeffenRenaud2010_Bridges_actual_avram_finite_mean_positive_greatest_root
import Theorems.hex_3e.hex_c0.Thm_AvramDividend_Classical_levy_laplace_exponent_convexOn_nonnegative
import Theorems.hex_86.hex_6d.Thm_AvramDividend_Classical_avram_wave4_p2_unbounded_scale_primitive_generator_residual_laplace
import Theorems.hex_f1.hex_50.Thm_AvramDividend_Classical_avram_wave4_05a_scale_primitive_residual_eq_one_of_laplace
import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.Analysis.Convex.Slope

open MeasureTheory Set AvramDividend.Classical
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (hX : ¬ X.HasMonotonePaths) (hσ : X.σ = 0) (hBV : ¬ X.BoundedVariation)
    (q : ℝ) (hq : 0 < q) (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hmean : LoeffenRenaud2010.finiteMean X.ν) :
    ∀ x > 0, X.generator (LoeffenRenaud2010.integratedScale W) x -
      q*LoeffenRenaud2010.integratedScale W x = 1 := by
  obtain ⟨_,hs⟩ := LoeffenRenaud2010.Bridges.actual_finite_mean_integrable_and_unbounded_standing X hmean
  have hS := hs hX hBV
  obtain ⟨r,hr,hroot⟩ := LoeffenRenaud2010.Bridges.actual_avram_finite_mean_positive_greatest_root X hX q hq hmean
  have hψ0 : X.ψ 0 = 0 := by simp [SpectrallyNegativeLevy.ψ,laplaceExponent]
  have hcv := AvramDividend.Classical.levy_laplace_exponent_convexOn_nonnegative X
  have hqgt (θ : ℝ) (hθ : r < θ) : q < X.ψ θ := by
    have ht := hr.trans hθ
    have hslope := hcv.secant_mono_aux2 (s := Ici 0) (x := 0) (y := r) (z := θ)
      (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht.le) hr hθ
    have he : X.ψ r = q := hroot.1.2
    rw [hψ0,he] at hslope
    simp only [sub_zero] at hslope
    have hmul := (le_div_iff₀ ht).1 hslope
    have hstrict : q < (q/r)*θ := by
      calc
        q = (q/r)*r := (div_mul_cancel₀ _ hr.ne').symm
        _ < _ := mul_lt_mul_of_pos_left hθ (div_pos hq hr)
    exact hstrict.trans_le hmul
  exact AvramDividend.Classical.avram_wave4_05a_scale_primitive_residual_eq_one_of_laplace
    X hS hBV q hq W hW r hr (fun θ hθ =>
    AvramDividend.Classical.avram_wave4_p2_unbounded_scale_primitive_generator_residual_laplace
      X hS hσ hBV q hq W hW θ (hr.trans hθ) (hqgt θ hθ))
