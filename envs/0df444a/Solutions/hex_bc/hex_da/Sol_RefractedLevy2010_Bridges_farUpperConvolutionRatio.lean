-- Prove2me | solution 1 for RefractedLevy2010.Bridges.farUpperConvolutionRatio
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T13:07:46.092782+00:00
-- url     : https://prove2.me/submissions/5cf96f9a-7751-4885-b916-2d36b2110b82

import Mathlib

open MeasureTheory Set Filter
open scoped Topology
noncomputable section

theorem solution (V g : ℝ → ℝ) (r b : ℝ) (hb : 0 ≤ b)
    (hVm : Measurable V) (hgm : Measurable g) (hV0 : ∀ x < 0, V x = 0)
    (hVn : ∀ x, 0 ≤ V x) (hVpos : ∀ x > 0, 0 < V x)
    (hgn : ∀ x ≥ b, 0 ≤ g x)
    (hT : ∀ z : ℝ, Tendsto (fun a : ℝ => V (a-z)/V a) atTop (𝓝 (Real.exp (-r*z))))
    (hB : ∀ a z : ℝ, 0 ≤ z → 0 < V a → V (a-z)/V a ≤ Real.exp (-r*z))
    (hI : IntegrableOn (fun z => Real.exp (-r*z)*g z) (Ioi b)) :
    Tendsto (fun a : ℝ => (∫ z in b..a,V (a-z)*g z)/V a) atTop
      (𝓝 (∫ z in Ioi b, Real.exp (-r*z)*g z)) := by
  let μ := volume.restrict (Ioi b)
  let F (a z : ℝ) := V (a-z)/V a*g z
  have hFin : Tendsto (fun a => ∫ z,F a z ∂μ) atTop (𝓝 (∫ z,Real.exp (-r*z)*g z ∂μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun z => Real.exp (-r*z)*g z)
    · exact Eventually.of_forall fun a =>
        (((hVm.comp (measurable_const.sub measurable_id)).div_const _).mul hgm).aestronglyMeasurable
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
      filter_upwards [ae_restrict_mem measurableSet_Ioi (μ := volume)] with z hz
      have hn := hgn z hz.le
      have hV := hVpos a ha
      rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (div_nonneg (hVn _) hV.le) hn)]
      exact mul_le_mul_of_nonneg_right (hB a z (hb.trans hz.le) hV) hn
    · exact hI
    · exact Eventually.of_forall fun z => (hT z).mul_const (g z)
  apply hFin.congr'
  filter_upwards [eventually_ge_atTop b] with a ha
  have hS : Ioc b a ∪ Ioi a = Ioi b := by
    ext z
    simp only [mem_union,mem_Ioc,mem_Ioi]
    constructor
    · rintro (h | h); exact h.1; exact ha.trans_lt h
    · intro h
      by_cases H : z ≤ a
      · exact Or.inl ⟨h,H⟩
      · exact Or.inr (lt_of_not_ge H)
  have hd : Disjoint (Ioc b a) (Ioi a) := disjoint_left.mpr fun _ h₁ h₂ => h₂.not_ge h₁.2
  have hZ : (∫ z in Ioi a, F a z) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi (μ := volume)] with z hz
    simp [F,hV0 (a-z) (sub_neg.mpr hz)]
  have hdecomp : (∫ z in Ioi b, F a z) = (∫ z in Ioc b a,F a z) := by
    rw [← hS,setIntegral_union hd measurableSet_Ioi,hZ,add_zero]
    · exact ((hI.mono_set (Ioc_subset_Ioi_self : Ioc b a ⊆ Ioi b)).mono'
        (((hVm.comp (measurable_const.sub measurable_id)).div_const _).mul hgm).aestronglyMeasurable
        (by
          by_cases hVa : V a = 0
          · filter_upwards [ae_restrict_mem measurableSet_Ioc (μ := volume)] with z hz
            simp only [F,hVa,div_zero,zero_mul,norm_zero]
            exact mul_nonneg (Real.exp_pos _).le (hgn z hz.1.le)
          · filter_upwards [ae_restrict_mem measurableSet_Ioc (μ := volume)] with z hz
            have hg := hgn z hz.1.le
            have hp := lt_of_le_of_ne (hVn a) (Ne.symm hVa)
            rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (div_nonneg (hVn _) hp.le) hg)]
            exact mul_le_mul_of_nonneg_right (hB a z (hb.trans hz.1.le) hp) hg))
    · have he : (fun z => F a z) =ᵐ[volume.restrict (Ioi a)] 0 := by
        filter_upwards [ae_restrict_mem measurableSet_Ioi (μ := volume)] with z hz
        simp [F,hV0 (a-z) (sub_neg.mpr hz)]
      exact (integrable_zero _ _ _).congr he.symm
  change (∫ z in Ioi b,F a z) = _
  rw [hdecomp,intervalIntegral.integral_of_le ha,← integral_div]
  apply integral_congr_ae
  exact Eventually.of_forall fun z => by dsimp only [F]; ring
