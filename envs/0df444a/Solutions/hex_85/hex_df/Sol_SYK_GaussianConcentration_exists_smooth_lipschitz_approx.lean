-- Prove2me | solution 1 for SYK.GaussianConcentration.exists_smooth_lipschitz_approx
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:07:34.537016+00:00
-- url     : https://prove2.me/submissions/a04d9280-450b-439f-9d47-ad6b4b5b07c7

module
public import Mathlib.Probability.Moments.SubGaussian
public import Definitions.hex_27.hex_d5.Def_SYK_Probability_GaussianConcentration_StandardGaussian
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Definitions.hex_c2.hex_a6.Def_SYK_Probability_GaussianConcentration_Smooth
public import Definitions.hex_6f.hex_d6.Def_SYK_Probability_GaussianConcentration_Lipschitz

set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal
open SYK SYK.GaussianConcentration
namespace SYK.GaussianConcentration
theorem _root_.solution {ι : Type*} [Fintype ι]
    (F : EuclideanSpace ℝ ι → ℝ) (L : ℝ) (hL : 0 ≤ L)
    (hLip : LipschitzWith L.toNNReal F) :
    ∃ Fn : ℕ → EuclideanSpace ℝ ι → ℝ,
      (∀ n, ContDiff ℝ 1 (Fn n)) ∧
      (∀ n x, ‖gradient (Fn n) x‖ ≤ L) ∧
      (∀ n x, |Fn n x| ≤ (|F 0| + L) + L * ‖x‖) ∧
      (∀ x, Filter.Tendsto (fun n => Fn n x) Filter.atTop (nhds (F x))) := by
  obtain ⟨Fn, hFn⟩ : ∃ (Fn : ℕ → (EuclideanSpace ℝ ι → ℝ)),
      (∀ n, ContDiff ℝ 1 (Fn n)) ∧
      (∀ n, LipschitzWith L.toNNReal (Fn n)) ∧
      (∀ n x, |Fn n x| ≤ |F 0| + L + L * ‖x‖) ∧
      (∀ x, Filter.Tendsto (fun n => Fn n x) Filter.atTop (nhds (F x))) := by
        have : ∀ n : ℕ, ∃ ψ : ContDiffBump (0 : EuclideanSpace ℝ ι),
          ψ.rIn = 1 / (n + 2) ∧ ψ.rOut = 2 / (n + 2) := by
          intro n
          refine ⟨⟨1 / (n + 2), 2 / (n + 2), by positivity, ?_⟩, rfl, rfl⟩
          rw [div_lt_div_iff_of_pos_right (by positivity)]
          norm_num
        choose ψ hψ using this
        refine ⟨fun n => convolution ((ψ n).normed volume) F (ContinuousLinearMap.lsmul ℝ ℝ)
          volume, ?_, ?_, ?_, ?_⟩
        · intro n
          apply HasCompactSupport.contDiff_convolution_left
          · exact (ψ n).hasCompactSupport_normed
          · exact ContDiffBump.contDiff_normed _
          · exact hLip.continuous.locallyIntegrable
        · intro n
          refine LipschitzWith.of_dist_le_mul ?_
          intro x y
          simp only [convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul,
            Real.coe_toNNReal']
          rw [dist_eq_norm, ← MeasureTheory.integral_sub]
          · refine le_trans (MeasureTheory.norm_integral_le_integral_norm _) (le_trans
              (MeasureTheory.integral_mono_of_nonneg
                (g := fun a => (ψ n).normed volume a * (L.toNNReal * dist x y)) ?_ ?_ ?_) ?_)
            · exact Filter.Eventually.of_forall fun _ => norm_nonneg _
            · exact MeasureTheory.Integrable.mul_const (ContDiffBump.integrable_normed _) _
            · filter_upwards [] with a
              rw [← mul_sub, norm_mul, Real.norm_of_nonneg (by exact (ψ n).nonneg_normed _)]
              exact mul_le_mul_of_nonneg_left (hLip.dist_le_mul _ _)
                (by exact (ψ n).nonneg_normed _) |> le_trans <| by simp
                                                                        [dist_eq_norm]
            · rw [MeasureTheory.integral_mul_const, (ψ n).integral_normed]
              simp only [one_mul, Real.coe_toNNReal', le_refl]
          · refine Continuous.integrable_of_hasCompactSupport ?_ ?_
            · exact Continuous.mul (ContDiffBump.continuous_normed _) (hLip.continuous.comp
                (continuous_const.sub continuous_id'))
            · have h_compact_support : HasCompactSupport (fun t => (ψ n).normed volume t) := by
                exact (ψ n).hasCompactSupport_normed
              exact h_compact_support.mono fun t ht => Function.support_mul_subset_left _ _ ht
          · refine Continuous.integrable_of_hasCompactSupport ?_ ?_
            · exact Continuous.mul (ContDiffBump.continuous_normed _) (hLip.continuous.comp
                (continuous_const.sub continuous_id'))
            · have h_compact_support : HasCompactSupport (fun t => (ψ n).normed volume t) := by
                exact (ψ n).hasCompactSupport_normed
              exact h_compact_support.mono fun x hx => Function.support_mul_subset_left _ _ hx
        · intro n x
          have h_bound : ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ ι) ((ψ n).rOut),
            |F (x - t)| ≤ |F 0| + L + L * ‖x‖ := by
            intro t ht
            have h_bound : |F (x - t)| ≤ |F 0| + L * ‖x - t‖ := by
              have hb : |F (x - t) - F 0| ≤ L * ‖x - t‖ := by
                simpa only [Real.dist_eq, dist_zero_right, Real.coe_toNNReal L hL] using
                  hLip.dist_le_mul (x - t) 0
              calc
                |F (x - t)| = |F (x - t) - F 0 + F 0| :=
                  congrArg abs (sub_add_cancel (F (x - t)) (F 0)).symm
                _ ≤ |F (x - t) - F 0| + |F 0| := abs_add_le _ _
                _ ≤ |F 0| + L * ‖x - t‖ := by
                  simpa only [add_comm] using add_le_add_right hb |F 0|
            have h_bound : ‖x - t‖ ≤ ‖x‖ + ‖t‖ := by
              exact norm_sub_le x t
            have h_bound : ‖t‖ ≤ 1 := by
              simp_all only [one_div, Metric.mem_ball, dist_zero_right]
              exact ht.le.trans (by rw [div_le_iff₀] <;> linarith)
            nlinarith [abs_nonneg (F 0), abs_nonneg (F (x - t))]
          have h_integral_bound : ∫ t, |(ψ n).normed volume t * F (x - t)| ∂volume ≤ ∫ t,
            (ψ n).normed volume t * (|F 0| + L + L * ‖x‖) ∂volume := by
            refine MeasureTheory.integral_mono_of_nonneg ?_ ?_ ?_
            · exact Filter.Eventually.of_forall fun t => abs_nonneg _
            · exact MeasureTheory.Integrable.mul_const (ContDiffBump.integrable_normed _) _
            · filter_upwards [] with t
              by_cases ht : t ∈ Metric.ball 0 (ψ n).rOut
              · rw [abs_mul, abs_of_nonneg (show 0 ≤ (ψ n).normed volume t from _)]
                · exact mul_le_mul_of_nonneg_left (h_bound t ht) (by exact (ψ n).nonneg_normed
                                                                         t)
                · exact (ψ n).nonneg_normed t
              · have hz : (ψ n).normed volume t = 0 :=
                  not_not.mp fun h => ht <|
                    by simpa using (ψ n).support_normed_eq.subset <| by simpa using h
                rw [hz]
                norm_num
          refine le_trans (MeasureTheory.norm_integral_le_integral_norm (_ : EuclideanSpace ℝ ι →
            ℝ)) (h_integral_bound.trans ?_)
          rw [MeasureTheory.integral_mul_const, ContDiffBump.integral_normed]
          norm_num
        · apply ContDiffBump.convolution_tendsto_right_of_continuous
          · simpa only [hψ] using tendsto_const_nhds.div_atTop
              (Filter.tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
          · exact hLip.continuous
  refine ⟨Fn, hFn.1, ?_, hFn.2.2.1, hFn.2.2.2⟩
  intro n x
  have h_grad : ‖fderiv ℝ (Fn n) x‖ ≤ L := by
    convert norm_fderiv_le_of_lipschitz ℝ (hFn.2.1 n) using 1
    rw [Real.coe_toNNReal _ hL]
  simp [gradient, h_grad]
end SYK.GaussianConcentration
