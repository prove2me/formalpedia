-- Prove2me | solution 1 for LoeffenRenaud2010.lemma52
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T12:47:05.658618+00:00
-- url     : https://prove2.me/submissions/0bea9127-e797-4cc4-a799-b994c47b8f31

import Theorems.hex_23.hex_cd.Thm_LoeffenRenaud2010_Bridges_finite_mean_far_negative_jump_envelope
import Theorems.hex_10.hex_c2.Thm_LoeffenRenaud2010_Bridges_negative_jump_measure_sigma_finite
import Theorems.hex_e7.hex_62.Thm_LoeffenRenaud2010_Bridges_causal_primitive_c1_data
import Theorems.hex_a1.hex_2c.Thm_LoeffenRenaud2010_Bridges_actual_causal_generator_integrable
import Theorems.hex_40.hex_3d.Thm_LoeffenRenaud2010_Bridges_actual_first_primitive_residual
import Theorems.hex_96.hex_0e.Thm_LoeffenRenaud2010_Bridges_actual_second_primitive_residual
import Theorems.hex_6a.hex_25.Thm_LoeffenRenaud2010_Bridges_actual_scale_harmonic_from_first_primitive
import Theorems.hex_5c.hex_ae.Thm_LoeffenRenaud2010_Bridges_barrier_base_harmonic_from_primitives
import Theorems.hex_20.hex_b1.Thm_AvramDividend_Classical_scaleFunction_zero_origin_gaussian_without_standing
import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators
noncomputable section
set_option autoImplicit false

theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : ¬ X.HasMonotonePaths)
    (q : ℝ) (hq : 0 < q) (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hreg : ContDiffOn ℝ 1 W (Ioi 0))
    (hmean : LoeffenRenaud2010.finiteMean X.ν)
    (S K : ℝ) (hK : 0 < K) (hK1 : K ≤ 1)
    (hac : LoeffenRenaud2010.LocallyLipschitzDerivative W) :
    ∀ x > (0 : ℝ), X.GeneratorIntegrable W x ∧
      X.generator W x - q*W x = 0 ∧
      X.GeneratorIntegrable (LoeffenRenaud2010.base W q (LoeffenRenaud2010.meanRate X) S K) x ∧
      X.generator (LoeffenRenaud2010.base W q (LoeffenRenaud2010.meanRate X) S K) x - q*(LoeffenRenaud2010.base W q (LoeffenRenaud2010.meanRate X) S K) x = 0 := by
  let I := LoeffenRenaud2010.integratedScale W
  let J := LoeffenRenaud2010.integratedScale I
  have hmW : Monotone W := by
    intro u v huv
    by_cases hu : 0 ≤ u
    · exact hW.2.2.2.1 hu (hu.trans huv) huv
    · rw [hW.1 u (lt_of_not_ge hu)]
      by_cases hv : 0 ≤ v
      · exact hW.2.1 v hv
      · rw [hW.1 v (lt_of_not_ge hv)]
  have hW0 (u : ℝ) : 0 ≤ W u := by
    by_cases hu : 0 ≤ u
    · exact hW.2.1 u hu
    · rw [hW.1 u (lt_of_not_ge hu)]
  letI : SigmaFinite X.ν := LoeffenRenaud2010.Bridges.negative_jump_measure_sigma_finite X.ν X.ν_Ici
    (fun δ hδ hδ1 => (LoeffenRenaud2010.Bridges.finite_mean_far_negative_jump_envelope
      X.ν δ hδ hδ1 X.ν_integrable hmean).1)
  have hσ0 : X.σ^2*W 0=0 := by
    rcases X.σ_nonneg.eq_or_lt with h|h
    · simp [← h]
    · rw [AvramDividend.Classical.scaleFunction_zero_origin_gaussian_without_standing X q hq W hW h,mul_zero]
  obtain ⟨hmI,hI0,hIN,_,hIC,hIL⟩ :=
    LoeffenRenaud2010.Bridges.causal_primitive_c1_data W hmW hW0 hW.1 hreg
  obtain ⟨hmJ,hJ0,_,_,hJC,hJL⟩ :=
    LoeffenRenaud2010.Bridges.causal_primitive_c1_data I hmI hI0 hIN (hIC.of_le (by norm_num))
  have hWi := LoeffenRenaud2010.Bridges.actual_causal_generator_integrable X hmean W hmW hW0 hreg hac
  have hIi := LoeffenRenaud2010.Bridges.actual_causal_generator_integrable X hmean I hmI hI0 (hIC.of_le (by norm_num)) hIL
  have hJi := LoeffenRenaud2010.Bridges.actual_causal_generator_integrable X hmean J hmJ hJ0 (hJC.of_le (by norm_num)) hJL
  have hIh := LoeffenRenaud2010.Bridges.actual_first_primitive_residual X hX q hq W hW hmean hreg hac hIi
  have hJh := LoeffenRenaud2010.Bridges.actual_second_primitive_residual X q W hW hreg hσ0 hIh
  have hWh := LoeffenRenaud2010.Bridges.actual_scale_harmonic_from_first_primitive X hX q hq W hW hmean hreg hac hIi hIh
  intro x hx
  have hIcx := (hIC x hx).contDiffAt (Ioi_mem_nhds hx)
  have hJcx := (hJC x hx).contDiffAt (Ioi_mem_nhds hx)
  exact ⟨hWi x hx,hWh x hx,
    LoeffenRenaud2010.Bridges.barrier_base_harmonic_from_primitives X q W hW hmean S K x
      (hIcx.differentiableAt (by norm_num)) (hJcx.differentiableAt (by norm_num))
      (Or.inr ⟨hIcx,hJcx⟩) (hIi x hx) (hJi x hx) (hIh x hx) (hJh x hx (hJi x hx))⟩
