-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.actual_avram_appendix_deficit_formula
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T08:55:49.633788+00:00
-- url     : https://prove2.me/submissions/a72787b3-3448-406d-8878-fb0c90af19df

import Theorems.hex_6c.hex_38.Thm_LoeffenRenaud2010_Bridges_actual_avram_lower_exit_esscher_strip
import Theorems.hex_98.hex_d2.Thm_LoeffenRenaud2010_Bridges_actual_avram_lower_exit_payoff_right_derivative
import Theorems.hex_c4.hex_41.Thm_LoeffenRenaud2010_Bridges_actual_avram_lower_exit_clock_measurable
import Theorems.hex_df.hex_01.Thm_LoeffenRenaud2010_Bridges_actual_avram_lower_exit_reserve_nonpositive
import Theorems.hex_81.hex_31.Thm_LoeffenRenaud2010_Bridges_finite_mean_avram_psi_right_derivative
import Theorems.hex_07.hex_68.Thm_LoeffenRenaud2010_Bridges_scale_window_right_derivative
import Theorems.hex_0b.hex_0d.Thm_LoeffenRenaud2010_Bridges_scale_window_triangle
import Theorems.hex_95.hex_c5.Thm_LoeffenRenaud2010_Bridges_lower_exit_deficit_differentiate
import Theorems.hex_3e.hex_c0.Thm_AvramDividend_Classical_levy_laplace_exponent_convexOn_nonnegative
import Theorems.hex_8a.hex_af.Thm_AvramDividend_Classical_rightContinuous_measurable_sections_joint_evaluation
import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Definitions.hex_95.hex_bf.Def_Kyprianou_Ch08_StageCFoundation_C

open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (q φ : ℝ) (hq : 0 < q) (hφ : 0 < φ)
    (hroot : IsGreatest {r : ℝ | 0 ≤ r ∧ X.ψ r = q} φ)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hmean : LoeffenRenaud2010.finiteMean X.ν) (x : ℝ) (hx : 0 ≤ x)
    (hI : Integrable (LoeffenRenaud2010.discountedTerminal X q x 0 1 (fun _ _ => 0)) P) :
    (∫ w, LoeffenRenaud2010.discountedTerminal X q x 0 1 (fun _ _ => 0) w ∂P) =
      x - LoeffenRenaud2010.meanRate X * LoeffenRenaud2010.integratedScale W x +
        q * (∫ z in (0 : ℝ)..x, LoeffenRenaud2010.integratedScale W z) -
        (q-φ*LoeffenRenaud2010.meanRate X)/φ^2 * W x := by
  let A (θ : ℝ) := ∫ w, Kyprianou.Ch08.StageB.downEsscherPayoff X.X q θ x w ∂P
  have hWnon := hW.2.1
  have hWC := hW.2.2.1
  have hWmono := hW.2.2.2.1
  have hc : ConvexOn ℝ (Ici 0) X.ψ :=
    AvramDividend.Classical.levy_laplace_exponent_convexOn_nonnegative X
  have hz : X.ψ 0 = 0 := by simp [SpectrallyNegativeLevy.ψ, laplaceExponent]
  have hJ := AvramDividend.Classical.rightContinuous_measurable_sections_joint_evaluation
    X.X (fun t => (X.adapted t).mono (𝓕.le t) le_rfl) X.rightCont
  have hT := LoeffenRenaud2010.Bridges.actual_avram_lower_exit_clock_measurable X (-x)
  have hY := LoeffenRenaud2010.Bridges.actual_avram_lower_exit_reserve_nonpositive X x
  have hA := LoeffenRenaud2010.Bridges.actual_avram_lower_exit_payoff_right_derivative
    X q x hq.le hx hJ hT hY hI
  have hWin := LoeffenRenaud2010.Bridges.scale_window_right_derivative W x hx hWC hWnon hWmono
  have hsub : Icc (0 : ℝ) x ⊆ Ici 0 := fun _ h => h.1
  have hIW : IntervalIntegrable W volume 0 x := (hWC.mono hsub).intervalIntegrable_of_Icc hx
  have hIy : IntervalIntegrable (fun y : ℝ => y * W y) volume 0 x := ((continuous_id.continuousOn : ContinuousOn (fun y : ℝ => y) (Icc 0 x)).mul
    (hWC.mono hsub)).intervalIntegrable_of_Icc hx
  have hψ := LoeffenRenaud2010.Bridges.finite_mean_avram_psi_right_derivative X hmean
  have hEq := LoeffenRenaud2010.Bridges.lower_exit_deficit_differentiate A X.ψ W
    x q φ (LoeffenRenaud2010.meanRate X) _ hx hφ hz hψ hIW hIy hWin hA
    (fun θ hθ hθφ => LoeffenRenaud2010.Bridges.actual_avram_lower_exit_esscher_strip
      X q φ hq hφ hroot hc hz W hW x θ hx hθ hθφ)
  rw [hEq]
  unfold LoeffenRenaud2010.integratedScale
  rw [LoeffenRenaud2010.Bridges.scale_window_triangle W x hx hWC]
