-- Prove2me | solution 1 for LoeffenRenaud2010.lemma32
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T11:18:59.815865+00:00
-- url     : https://prove2.me/submissions/404f92e4-7872-4167-981b-b552293b84d2

import Theorems.hex_1e.hex_d1.Thm_LoeffenRenaud2010_Bridges_actual_avram_finite_mean_positive_greatest_root
import Theorems.hex_fb.hex_10.Thm_LoeffenRenaud2010_Bridges_actual_avram_fixed_width_scale_ratios
import Theorems.hex_d6.hex_a0.Thm_LoeffenRenaud2010_Bridges_scale_tilt_of_exit_ratio_bound
import Theorems.hex_bc.hex_9e.Thm_LoeffenRenaud2010_Bridges_actual_affine_valuation_positive_barrier
import Theorems.hex_63.hex_a1.Thm_LoeffenRenaud2010_Bridges_actual_affine_valuation_zero_barrier
import Theorems.hex_02.hex_cd.Thm_LoeffenRenaud2010_Bridges_actual_affine_valuation_above_barrier
import Theorems.hex_30.hex_8e.Thm_AvramDividend_Classical_scale_deriv_pos_of_normalized_monotone
import Theorems.hex_3e.hex_c0.Thm_AvramDividend_Classical_levy_laplace_exponent_convexOn_nonnegative
import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators
noncomputable section
set_option autoImplicit false

theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : ¬ X.HasMonotonePaths)
    [𝓕.IsRightContinuous]
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (q : ℝ) (hq : 0 < q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hreg : ContDiffOn ℝ 1 W (Ioi 0))
    (hmean : LoeffenRenaud2010.finiteMean X.ν)
    (S K : ℝ) (hK : 0 < K) (hK1 : K ≤ 1) :
    ∀ b x : ℝ, 0 ≤ b → 0 ≤ x →
      LoeffenRenaud2010.admissible X x (barrierStrategy X x b) ∧
      LoeffenRenaud2010.strategyValue X q x S K (barrierStrategy X x b) =
        (LoeffenRenaud2010.barrierValue W q (LoeffenRenaud2010.meanRate X) S K b x : EReal) := by
  obtain ⟨φ,hφ,hr⟩ := LoeffenRenaud2010.Bridges.actual_avram_finite_mean_positive_greatest_root X hX q hq hmean
  have hψ0 : X.ψ 0 = 0 := by simp [SpectrallyNegativeLevy.ψ,laplaceExponent]
  have hc := AvramDividend.Classical.levy_laplace_exponent_convexOn_nonnegative X
  obtain ⟨hp,H⟩ := LoeffenRenaud2010.Bridges.actual_avram_fixed_width_scale_ratios X q φ hq hφ hr hc hψ0 W hW
  have hmon := LoeffenRenaud2010.Bridges.scale_tilt_of_exit_ratio_bound W φ hp
    (fun x t hx ht => by simpa only [neg_mul] using (H t ht).2.1 x hx)
  have hd := AvramDividend.Classical.scale_deriv_pos_of_normalized_monotone W φ hφ hp hmon
    (fun x hx => (hreg.differentiableOn (by norm_num) x hx).differentiableAt (Ioi_mem_nhds hx))
  have unfoldVal (b x : ℝ) (hb : 0 ≤ b) (hx : 0 ≤ x) (hxb : x ≤ b) :
      LoeffenRenaud2010.admissible X x (barrierStrategy X x b) ∧
      LoeffenRenaud2010.strategyValue X q x S K (barrierStrategy X x b) =
        (LoeffenRenaud2010.barrierValue W q (LoeffenRenaud2010.meanRate X) S K b x : EReal) := by
    rcases hb.eq_or_lt with he | hb'
    · have h0 : b = 0 := he.symm
      have hx0 : x = 0 := le_antisymm (hxb.trans_eq h0) hx
      subst b
      subst x
      exact LoeffenRenaud2010.Bridges.actual_affine_valuation_zero_barrier
        X hX hcomplete q φ hq hφ hr W hW hreg hmean S K hd hmon
    · exact LoeffenRenaud2010.Bridges.actual_affine_valuation_positive_barrier
        X hX hcomplete q φ hq hφ hr W hW hreg hmean S K b x hb' hx hxb (hd b hb')
  intro b x hb hx
  by_cases hxb : x ≤ b
  · exact unfoldVal b x hb hx hxb
  · exact LoeffenRenaud2010.Bridges.actual_affine_valuation_above_barrier
      X hX hcomplete q hq W hW hreg hmean S K b x hb (lt_of_not_ge hxb) (unfoldVal b b hb hb le_rfl).2

