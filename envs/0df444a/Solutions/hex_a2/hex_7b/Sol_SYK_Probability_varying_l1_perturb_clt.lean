-- Prove2me | solution 1 for SYK.Probability.varying_l1_perturb_clt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:05:40.448273+00:00
-- url     : https://prove2.me/submissions/2aff4208-a8ac-45be-915b-6de346a88926

module
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Definitions.hex_14.hex_82.Def_SYK_Probability_LpDistributionTransfer

set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology
open SYK SYK.Probability
namespace SYK.Probability
theorem _root_.solution
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μs : (n : ℕ) → Measure (Ω n)) [∀ n, IsProbabilityMeasure (μs n)]
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (X Y : (n : ℕ) → Ω n → ℝ) (Z : ℝ → ℝ)
    (hX : TendstoInDistribution X atTop Z μs ν)
    (hY : ∀ n, AEMeasurable (Y n) (μs n))
    (hErrInt : ∀ n, Integrable (fun ω => Y n ω - X n ω) (μs n))
    (hErr : Tendsto (fun n => ∫ ω, ‖Y n ω - X n ω‖ ∂μs n)
      atTop (𝓝 0)) :
    TendstoInDistribution Y atTop Z μs ν := by
  refine ⟨hY, hX.aemeasurable_limit, ?_⟩
  refine tendsto_iff_forall_lipschitz_integral_tendsto.mpr ?_
  intro F ⟨M, hF_bounded⟩ ⟨L, hF_lip⟩
  have hF_cont : Continuous F := hF_lip.continuous
  have hbase := (tendsto_iff_forall_lipschitz_integral_tendsto.mp hX.tendsto)
    F ⟨M, hF_bounded⟩ ⟨L, hF_lip⟩
  have hbound (n : ℕ) :
      |(∫ ω, F ω ∂(μs n).map (Y n)) -
        (∫ ω, F ω ∂(μs n).map (X n))| ≤
        (L : ℝ) * ∫ ω, ‖Y n ω - X n ω‖ ∂μs n := by
    have h_int_Y : Integrable (fun ω => F (Y n ω)) (μs n) := by
      refine Integrable.of_bound
        (hF_cont.measurable.comp_aemeasurable (hY n)).aestronglyMeasurable
        (‖F (0:ℝ)‖ + M) (ae_of_all _ fun ω => ?_)
      specialize hF_bounded (Y n ω) 0
      rw [← sub_le_iff_le_add']
      exact (abs_sub_abs_le_abs_sub (F (Y n ω)) (F 0)).trans hF_bounded
    have h_int_X : Integrable (fun ω => F (X n ω)) (μs n) := by
      refine Integrable.of_bound
        (hF_cont.measurable.comp_aemeasurable (hX.forall_aemeasurable n)).aestronglyMeasurable
        (‖F (0:ℝ)‖ + M) (ae_of_all _ fun ω => ?_)
      specialize hF_bounded (X n ω) 0
      rw [← sub_le_iff_le_add']
      exact (abs_sub_abs_le_abs_sub (F (X n ω)) (F 0)).trans hF_bounded
    rw [integral_map (hY n) hF_cont.aestronglyMeasurable,
      integral_map (hX.forall_aemeasurable n) hF_cont.aestronglyMeasurable,
      ← integral_sub h_int_Y h_int_X, ← Real.norm_eq_abs]
    calc
      ‖∫ ω, F (Y n ω) - F (X n ω) ∂μs n‖ ≤
          ∫ ω, ‖F (Y n ω) - F (X n ω)‖ ∂μs n :=
        norm_integral_le_integral_norm _
      _ ≤ ∫ ω, (L : ℝ) * ‖Y n ω - X n ω‖ ∂μs n := by
        apply integral_mono
        · exact (h_int_Y.sub h_int_X).norm
        · exact (hErrInt n).norm.const_mul _
        · intro ω
          exact hF_lip.norm_sub_le _ _
      _ = (L : ℝ) * ∫ ω, ‖Y n ω - X n ω‖ ∂μs n := by
        rw [integral_const_mul]
  have hdiff : Tendsto (fun n =>
      (∫ ω, F ω ∂(μs n).map (Y n)) -
        (∫ ω, F ω ∂(μs n).map (X n))) atTop (𝓝 0) := by
    have hR : Tendsto (fun n => (L : ℝ) *
        ∫ ω, ‖Y n ω - X n ω‖ ∂μs n) atTop (𝓝 0) := by
      simpa using hErr.const_mul (L : ℝ)
    have hAbs := squeeze_zero (fun n => abs_nonneg _) hbound hR
    rw [tendsto_zero_iff_abs_tendsto_zero]
    exact hAbs
  simp only [ProbabilityMeasure.coe_mk] at hbase
  convert hdiff.add hbase using 1
  · ext n
    abel
  · simp
end SYK.Probability
