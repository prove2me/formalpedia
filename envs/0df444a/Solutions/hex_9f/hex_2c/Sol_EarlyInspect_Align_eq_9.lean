-- Prove2me | solution 1 for EarlyInspect.Align.eq_9
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T21:49:05.788659+00:00
-- url     : https://prove2.me/submissions/2c41d276-766b-446a-afdc-99fb184939cf

import Mathlib
import Definitions.hex_1c.hex_16.Def_InventoryControl_newsboy
import Definitions.hex_cb.hex_0b.Def_EarlyInspect_Align_Model

open MeasureTheory ProbabilityTheory InventoryControl Set

namespace EarlyInspectEq9

lemma var_ne (σ : ℝ) (hσ : 0 < σ) : Real.toNNReal (σ ^ 2) ≠ 0 := by
  simp only [ne_eq, Real.toNNReal_eq_zero, not_le]; positivity

lemma cdf_eq_Φ (μ σ S : ℝ) (hσ : 0 < σ) :
    (newsboyDemand μ σ).real (Iic S) = EarlyInspect.Align.Φ ((S - μ) / σ) := by
  have hmap : (newsboyDemand μ σ).map (fun x => (x - μ) / σ) = gaussianReal 0 1 := by
    have h1 : (fun x : ℝ => (x - μ) / σ) = (· / σ) ∘ (· - μ) := rfl
    rw [newsboyDemand_eq, h1, ← Measure.map_map (by fun_prop) (by fun_prop),
      gaussianReal_map_sub_const, gaussianReal_map_div_const]
    congr 1
    · simp
    · ext; simp [hσ.le, (pow_pos hσ 2).ne']
  rw [EarlyInspect.Align.Φ, cdf_eq_real, ← hmap, map_measureReal_apply (by fun_prop) measurableSet_Iic]
  congr 1
  ext x
  simp only [mem_preimage, mem_Iic]
  rw [div_le_div_iff_of_pos_right hσ]; constructor <;> intro h <;> linarith

lemma deriv_first (μ σ S : ℝ) (hσ : 0 < σ) :
    HasDerivAt (fun S => ∫ x, max (S - x) 0 ∂(newsboyDemand μ σ))
      (EarlyInspect.Align.Φ ((S - μ) / σ)) S := by
  set N := newsboyDemand μ σ
  have hint : Integrable id N :=
    (memLp_id_gaussianReal (μ := μ) (v := Real.toNNReal (σ ^ 2)) 1).integrable le_rfl
  have hnull : ∀ᵐ x ∂N, x ≠ S := by
    have : N {S} = 0 := by
      simp only [N, newsboyDemand_eq]
      haveI := nullSingletonClass_gaussianReal (μ := μ) (var_ne σ hσ)
      exact measure_singleton S
    exact measure_eq_zero_iff_ae_notMem.mp this |>.mono fun x hx => by simpa using hx
  obtain ⟨-, h⟩ := hasDerivAt_integral_of_dominated_loc_of_lip (μ := N)
    (F := fun S x => max (S - x) 0) (F' := (Iio S).indicator (fun _ => (1 : ℝ)))
    (bound := fun _ => 1) (s := univ) (x₀ := S) Filter.univ_mem
    (Filter.Eventually.of_forall fun _ => by fun_prop)
    (by
      refine Integrable.mono' ((integrable_const |S|).add hint.abs) (by fun_prop) ?_
      refine Filter.Eventually.of_forall fun x => ?_
      simp only [Real.norm_eq_abs, Pi.add_apply, id]
      rw [abs_le]; constructor
      · have := le_max_right (S - x) 0; have := abs_nonneg S; have := abs_nonneg x; linarith
      · rcases le_total (S - x) 0 with h | h
        · rw [max_eq_right h]; positivity
        · rw [max_eq_left h]; have := le_abs_self S; have := neg_abs_le x; linarith)
    ((measurable_const.indicator measurableSet_Iio).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun x => by
      have : LipschitzWith 1 (fun S : ℝ => max (S - x) 0) :=
        LipschitzWith.of_dist_le_mul fun a b => by
          simp only [Real.dist_eq, NNReal.coe_one, one_mul]
          calc |max (a - x) 0 - max (b - x) 0| ≤ |(a - x) - (b - x)| := abs_max_sub_max_le_abs _ _ _
            _ = |a - b| := by ring_nf
      simpa using this.lipschitzOnWith (s := univ))
    (integrable_const _)
    (hnull.mono fun x hx => by
      rcases lt_or_gt_of_ne hx with h | h
      · have hd : HasDerivAt (fun S' => S' - x) 1 S := (hasDerivAt_id S).sub_const x
        refine (hd.congr_of_eventuallyEq ?_).congr_deriv (by simp [h])
        filter_upwards [lt_mem_nhds h] with y hy
        exact max_eq_left (by linarith)
      · refine ((hasDerivAt_const S (0 : ℝ)).congr_of_eventuallyEq ?_).congr_deriv (by simp [not_lt.mpr h.le])
        filter_upwards [gt_mem_nhds h] with y hy
        exact max_eq_right (by linarith))
  refine h.congr_deriv ?_
  rw [integral_indicator_const _ measurableSet_Iio, smul_eq_mul, mul_one, ← cdf_eq_Φ μ σ S hσ]
  simp only [N, newsboyDemand_eq]
  haveI := nullSingletonClass_gaussianReal (μ := μ) (var_ne σ hσ)
  exact (measureReal_congr (Iio_ae_eq_Iic (μ := gaussianReal μ (Real.toNNReal (σ ^ 2))) (a := S)))

lemma deriv_second (m s S : ℝ) (hs : 0 < s) :
    HasDerivAt (fun S => (newsboyDemand m s).real (Ici S))
      (-gaussianPDFReal m (Real.toNNReal (s ^ 2)) S) S := by
  set v := Real.toNNReal (s ^ 2)
  set f := gaussianPDFReal m v
  have hv : v ≠ 0 := var_ne s hs
  have hfi : Integrable f := integrable_gaussianPDFReal m v
  have hfc : Continuous f := by
    simp only [f, gaussianPDFReal_def]; fun_prop
  have key : ∀ y, (newsboyDemand m s).real (Ici y) = 1 - (∫ x in Iic 0, f x) - ∫ x in (0)..y, f x := by
    intro y
    haveI := nullSingletonClass_gaussianReal (μ := m) hv
    have h1 : (gaussianReal m v).real (Iic y) = ∫ x in Iic y, f x := by
      rw [measureReal_def, gaussianReal_apply_eq_integral _ hv,
        ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Iic fun x _ => gaussianPDFReal_nonneg _ _ _)]
    have h2 := measureReal_add_measureReal_compl (μ := gaussianReal m v) (measurableSet_Iio (a := y))
    rw [compl_Iio, measureReal_congr (Iio_ae_eq_Iic (μ := gaussianReal m v) (a := y)), h1] at h2
    rw [← intervalIntegral.integral_Iic_sub_Iic hfi.integrableOn hfi.integrableOn]
    simp only [newsboyDemand_eq, probReal_univ] at h2 ⊢
    linarith
  have hd : HasDerivAt (fun y => 1 - (∫ x in Iic 0, f x) - ∫ x in (0)..y, f x) (-f S) S := by
    have := intervalIntegral.integral_hasDerivAt_right (hfc.intervalIntegrable 0 S)
      (hfc.stronglyMeasurableAtFilter _ _) hfc.continuousAt
    simpa using (this.const_sub (1 - ∫ x in Iic 0, f x))
  exact hd.congr_of_eventuallyEq (Filter.Eventually.of_forall key)

end EarlyInspectEq9

theorem solution (μ σ M t : ℝ) (hσ : 0 < σ) (ht : 0 < t) (ht1 : t < 1) (S : ℝ) :
    HasDerivAt (EarlyInspect.Align.agentCost μ σ M t)
      (EarlyInspect.Align.omega μ σ M t ((S - μ) / σ)) S := by
  have hst : 0 < Real.sqrt t * σ := mul_pos (Real.sqrt_pos.mpr ht) hσ
  have h := (EarlyInspectEq9.deriv_first μ σ S hσ).add
    ((EarlyInspectEq9.deriv_second (t * μ) (Real.sqrt t * σ) S hst).const_mul M)
  refine h.congr_deriv ?_
  have hpdf : gaussianPDFReal (t * μ) (Real.toNNReal ((Real.sqrt t * σ) ^ 2)) S =
      1 / (Real.sqrt t * σ) * EarlyInspect.Align.φ ((μ / σ * (1 - t) + (S - μ) / σ) / Real.sqrt t) := by
    have harg : (μ / σ * (1 - t) + (S - μ) / σ) / Real.sqrt t = (S - t * μ) / (Real.sqrt t * σ) := by
      field_simp; ring
    rw [harg, EarlyInspect.Align.φ, gaussianPDFReal, gaussianPDFReal,
      Real.coe_toNNReal _ (sq_nonneg _)]
    simp only [NNReal.coe_one, mul_one, sub_zero]
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hst.le, div_pow]
    field_simp
  rw [EarlyInspect.Align.omega, hpdf]
  ring
