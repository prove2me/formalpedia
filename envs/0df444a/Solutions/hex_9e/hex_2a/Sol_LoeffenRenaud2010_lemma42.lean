-- Prove2me | solution 1 for LoeffenRenaud2010.lemma42
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T11:37:17.946018+00:00
-- url     : https://prove2.me/submissions/1a575884-253b-413c-a96a-9f7b6c2dd459

import Theorems.hex_c1.hex_50.Thm_LoeffenRenaud2010_lemma41
import Theorems.hex_cf.hex_c9.Thm_LoeffenRenaud2010_Bridges_actual_affine_barrier_coefficient_upper_semicontinuous
import Theorems.hex_9e.hex_5d.Thm_LoeffenRenaud2010_Bridges_positive_liminf_from_reciprocal_usc
import Theorems.hex_a1.hex_22.Thm_LoeffenRenaud2010_Bridges_barrier_coefficient_shape
import Theorems.hex_01.hex_2b.Thm_LoeffenRenaud2010_Bridges_scale_primitive_continuous_derivative
import Theorems.hex_1e.hex_d1.Thm_LoeffenRenaud2010_Bridges_actual_avram_finite_mean_positive_greatest_root
import Theorems.hex_fb.hex_10.Thm_LoeffenRenaud2010_Bridges_actual_avram_fixed_width_scale_ratios
import Theorems.hex_d6.hex_a0.Thm_LoeffenRenaud2010_Bridges_scale_tilt_of_exit_ratio_bound
import Theorems.hex_3e.hex_c0.Thm_AvramDividend_Classical_levy_laplace_exponent_convexOn_nonnegative
import Theorems.hex_9d.hex_f6.Thm_AvramDividend_Classical_positive_ratio_order_log_concave_of_differentiable
import Theorems.hex_30.hex_8e.Thm_AvramDividend_Classical_scale_deriv_pos_of_normalized_monotone
import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : ¬ X.HasMonotonePaths)
    (q : ℝ) (hq : 0 < q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hreg : ContDiffOn ℝ 1 W (Ioi 0))
    (hmean : LoeffenRenaud2010.finiteMean X.ν)
    (S K : ℝ) (hK : 0 < K) (hK1 : K ≤ 1)
    (hlc : LoeffenRenaud2010.LogConvex (deriv W)) :
    IsGreatest (LoeffenRenaud2010.maximisers W q (LoeffenRenaud2010.meanRate X) S K) (LoeffenRenaud2010.bStar W q (LoeffenRenaud2010.meanRate X) S K) ∧
      (∃ a : ℝ, 0 ≤ a ∧ MonotoneOn (LoeffenRenaud2010.F W q (LoeffenRenaud2010.meanRate X) S K) (Ioo 0 a) ∧
        AntitoneOn (LoeffenRenaud2010.F W q (LoeffenRenaud2010.meanRate X) S K) (Ioi a)) ∧
      AntitoneOn (LoeffenRenaud2010.F W q (LoeffenRenaud2010.meanRate X) S K) (Ioi (LoeffenRenaud2010.bStar W q (LoeffenRenaud2010.meanRate X) S K)) := by
  let m := LoeffenRenaud2010.meanRate X
  obtain ⟨hNo,hB⟩ := LoeffenRenaud2010.lemma41 X hX q hq W hW hreg hmean S K hK hK1
  obtain ⟨φ,hφ,hr⟩ := LoeffenRenaud2010.Bridges.actual_avram_finite_mean_positive_greatest_root X hX q hq hmean
  have hc := AvramDividend.Classical.levy_laplace_exponent_convexOn_nonnegative X
  have hz : X.ψ 0 = 0 := by simp [SpectrallyNegativeLevy.ψ,laplaceExponent]
  obtain ⟨hp,hR⟩ := LoeffenRenaud2010.Bridges.actual_avram_fixed_width_scale_ratios X q φ hq hφ hr hc hz W hW
  have hdiff (x : ℝ) (hx : 0 < x) : DifferentiableAt ℝ W x :=
    (hreg.differentiableOn (by norm_num) x hx).differentiableAt (Ioi_mem_nhds hx)
  have hlog := AvramDividend.Classical.positive_ratio_order_log_concave_of_differentiable W hp
    (fun x hx => ((hdiff x hx).hasDerivAt.log (hp x hx).ne').differentiableAt)
    (fun x y t hx hxy ht => (hR t ht).1 hx (hx.trans_le hxy) hxy)
  have hnorm := LoeffenRenaud2010.Bridges.scale_tilt_of_exit_ratio_bound W φ hp
    (fun x t hx ht => by simpa only [neg_mul] using (hR t ht).2.1 x hx)
  have hDpos := AvramDividend.Classical.scale_deriv_pos_of_normalized_monotone W φ hφ hp hnorm hdiff
  have hUC := LoeffenRenaud2010.Bridges.actual_affine_barrier_coefficient_upper_semicontinuous
    X q φ hq hφ hr hc hz W hW hreg hp hDpos hlog hnorm m 0 0 zero_le_one
  have hD0 := LoeffenRenaud2010.Bridges.positive_liminf_from_reciprocal_usc W hDpos
    (by simpa [LoeffenRenaud2010.F,LoeffenRenaud2010.A] using hUC 0 (mem_Ici.mpr le_rfl))
  have hglog : ConvexOn ℝ (Ioi 0) (fun x => Real.log (deriv W x)) :=
    hlc.elim (fun h => False.elim ((hDpos 1 zero_lt_one).ne' (h 1 zero_lt_one))) And.right
  have hgC : ContinuousOn (deriv W) (Ioi 0) := by
    have H := hreg.continuousOn_derivWithin (uniqueDiffOn_Ioi (0 : ℝ)) (by norm_num)
    exact H.congr (fun z hz' => (derivWithin_of_mem_nhds (Ioi_mem_nhds (mem_Ioi.mp hz'))).symm)
  obtain ⟨hiC,hiD⟩ := LoeffenRenaud2010.Bridges.scale_primitive_continuous_derivative W hW.2.2.1
  exact ⟨hB,LoeffenRenaud2010.Bridges.barrier_coefficient_shape W q m S K
    (LoeffenRenaud2010.bStar W q m S K) hq.le hK.le hK1 (hW.2.1 0 le_rfl)
    hW.2.2.1 hgC hiC hp hDpos (fun x hx => (hdiff x hx).hasDerivAt) hiD hlog hglog hD0
    (hNo 1 zero_lt_one) hB.1.1 hB.1.2⟩
