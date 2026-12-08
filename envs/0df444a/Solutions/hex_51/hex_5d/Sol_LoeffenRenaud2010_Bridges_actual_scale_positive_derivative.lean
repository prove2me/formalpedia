-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.actual_scale_positive_derivative
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T13:30:16.355307+00:00
-- url     : https://prove2.me/submissions/654b743e-4803-4b9e-ab9f-16274b97d885

import Theorems.hex_1e.hex_d1.Thm_LoeffenRenaud2010_Bridges_actual_avram_finite_mean_positive_greatest_root
import Theorems.hex_fb.hex_10.Thm_LoeffenRenaud2010_Bridges_actual_avram_fixed_width_scale_ratios
import Theorems.hex_d6.hex_a0.Thm_LoeffenRenaud2010_Bridges_scale_tilt_of_exit_ratio_bound
import Theorems.hex_3e.hex_c0.Thm_AvramDividend_Classical_levy_laplace_exponent_convexOn_nonnegative
import Theorems.hex_30.hex_8e.Thm_AvramDividend_Classical_scale_deriv_pos_of_normalized_monotone
import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model

open MeasureTheory Set AvramDividend.Classical
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (hX : ¬ X.HasMonotonePaths) (q : ℝ) (hq : 0 < q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hm : LoeffenRenaud2010.finiteMean X.ν) (hC : ContDiffOn ℝ 1 W (Ioi 0)) :
    ∀ x > 0, 0 < deriv W x := by
  obtain ⟨φ,hφ,hr⟩ := LoeffenRenaud2010.Bridges.actual_avram_finite_mean_positive_greatest_root X hX q hq hm
  have hc := AvramDividend.Classical.levy_laplace_exponent_convexOn_nonnegative X
  have hz : X.ψ 0=0 := by simp [SpectrallyNegativeLevy.ψ,laplaceExponent]
  obtain ⟨hp,hR⟩ := LoeffenRenaud2010.Bridges.actual_avram_fixed_width_scale_ratios X q φ hq hφ hr hc hz W hW
  have hdiff (x : ℝ) (hx : 0 < x) : DifferentiableAt ℝ W x :=
    (hC.differentiableOn (by norm_num) x hx).differentiableAt (Ioi_mem_nhds hx)
  have hnorm := LoeffenRenaud2010.Bridges.scale_tilt_of_exit_ratio_bound W φ hp
    (fun x t hx ht => by simpa only [neg_mul] using (hR t ht).2.1 x hx)
  exact AvramDividend.Classical.scale_deriv_pos_of_normalized_monotone W φ hφ hp hnorm hdiff
