-- Prove2me | solution 1 for SYK.CLT.Setting.scaled_integral_logLinearError_tendsto_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:16:04.068556+00:00
-- url     : https://prove2.me/submissions/b8c0eed3-5383-45ba-89ce-88d1cc9d976f

module
public import Definitions.hex_5e.hex_01.Def_SYK_CLT_Log_Taylor
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Algebra.Order.Star.Real
public import Definitions.hex_69.hex_93.Def_SYK_CLT_Chaos_SecondChaosAsymptotic
public import Definitions.hex_45.hex_89.Def_SYK_CLT_Limit_EuclideanRelativeCLT
public import Definitions.hex_9f.hex_b9.Def_SYK_CLT_Limit_QuadraticGaussianVariance
public import Definitions.hex_9a.hex_75.Def_SYK_CLT_Log_EventBound
public import Definitions.hex_14.hex_82.Def_SYK_Probability_LpDistributionTransfer
public import Definitions.hex_d6.hex_c4.Def_SYK_CLT_Log_Asymptotics
public import Theorems.hex_6b.hex_45.Thm_SYK_CLT_Setting_scaled_sq_Y_lt_half_tendsto_zero
public import Theorems.hex_44.hex_b7.Thm_SYK_CLT_Setting_integral_logLinearError_le_variance_tail
public import Theorems.hex_ff.hex_9d.Thm_SYK_CLT_Setting_Y_zero
public import Theorems.hex_b5.hex_f6.Thm_SYK_CLT_Setting_logFluctuation_zero
public import Theorems.hex_c3.hex_0a.Thm_SYK_CLT_Setting_logLinearError_nonneg
public import Theorems.hex_66.hex_65.Thm_SYK_CLT_Setting_log_meanZ_le_linear_eventually
public import Theorems.hex_ff.hex_19.Thm_SYK_CLT_Setting_log_meanZ_nonneg
public import Theorems.hex_22.hex_81.Thm_SYK_CLT_Setting_meanLogZ_zero
public import Theorems.hex_f0.hex_15.Thm_SYK_CLT_Setting_meanZ_zero
public import Theorems.hex_eb.hex_e8.Thm_SYK_CLT_Setting_relativeFluctuation_zero
public import Theorems.hex_b0.hex_50.Thm_SYK_CLT_Setting_scaled_varianceY_pi_tendsto
public import Theorems.hex_a7.hex_cc.Thm_SYK_CLT_Setting_varianceZ_zero
public import Theorems.hex_29.hex_82.Thm_SYK_CLT_partitionFunction_zero
public import Theorems.hex_48.hex_50.Thm_SYK_CLT_realPartitionFunction_zero
public import Theorems.hex_4c.hex_29.Thm_SYK_CLT_realPartitionFunction_zero_coupling
public import Theorems.hex_16.hex_28.Thm_SYK_MatrixAnalysis_normalizedTraceCLM_apply
public import Theorems.hex_6d.hex_75.Thm_SYK_MatrixAnalysis_normalizedTrace_one
public import Theorems.hex_80.hex_c4.Thm_SYK_gibbsOperator_zero
public import Theorems.hex_cf.hex_27.Thm_SYK_length_orderedIndices
public import Theorems.hex_c4.hex_2e.Thm_SYK_normalizedHamiltonian_zero
public import Theorems.hex_71.hex_ee.Thm_SYK_normalizedTrace_one
public import Theorems.hex_63.hex_2c.Thm_SYK_partitionFunction_zero
public import Theorems.hex_5d.hex_7b.Thm_SYK_standardGaussianMeasure_eq_onEuclidean
attribute [local simp] SYK.CLT.Setting.Y_zero
attribute [local simp] SYK.CLT.Setting.logFluctuation_zero
attribute [local simp] SYK.CLT.Setting.meanLogZ_zero
attribute [local simp] SYK.CLT.Setting.meanZ_zero
attribute [local simp] SYK.CLT.Setting.relativeFluctuation_zero
attribute [local simp] SYK.CLT.Setting.varianceZ_zero
attribute [local simp] SYK.CLT.partitionFunction_zero
attribute [local simp] SYK.CLT.realPartitionFunction_zero
attribute [local simp] SYK.CLT.realPartitionFunction_zero_coupling
attribute [local simp] SYK.MatrixAnalysis.normalizedTraceCLM_apply
attribute [local simp] SYK.MatrixAnalysis.normalizedTrace_one
attribute [local simp] SYK.gibbsOperator_zero
attribute [local simp] SYK.length_orderedIndices
attribute [local simp] SYK.normalizedHamiltonian_zero
attribute [local simp] SYK.normalizedTrace_one
attribute [local simp] SYK.partitionFunction_zero
attribute [local simp] SYK.standardGaussianMeasure_eq_onEuclidean


section
public section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology
open SYK.GaussianChaos SYK.Probability
namespace SYK.CLT
private theorem Setting.fluctuationScale_tendsto_atTop {q : ℕ} (S : Setting q) :
    Tendsto S.fluctuationScale atTop atTop := by
  have hN : Tendsto (fun n => (S.N n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp S.N_tendsto
  have he : q / 2 - 1 ≠ 0 := by
    have hq := S.q_ge_four
    omega
  change Tendsto (fun n => (S.N n : ℝ) ^ (q / 2 - 1)) atTop atTop
  simpa only [Function.comp_def] using (tendsto_pow_atTop he).comp hN
private theorem Setting.N_le_fluctuationScale {q : ℕ} (S : Setting q) (n : ℕ) :
    (S.N n : ℝ) ≤ S.fluctuationScale n := by
  have hN : (1 : ℝ) ≤ S.N n := by
    exact_mod_cast (show 1 ≤ S.N n from
      le_trans (by decide : 1 ≤ 4) (S.q_ge_four.trans (S.q_le_N n)))
  have he : q / 2 - 1 ≠ 0 := by
    have hq := S.q_ge_four
    omega
  exact le_self_pow₀ hN he
private theorem Setting.scaled_log_meanZ_Y_lt_half_tendsto_zero {q : ℕ}
    (S : Setting q) (hFE : AnnealedInput q S) :
    ∃ βq : ℝ, 0 < βq ∧ ∀ β : ℝ, |β| < βq →
      Tendsto (fun n => S.fluctuationScale n * Real.log (S.meanZ β n) *
        (standardGaussianMeasure (S.N n) q).real
          {g | S.Y β n g < (1 / 2 : ℝ)}) atTop (𝓝 0) := by
  obtain ⟨βq, hβq, htail⟩ := S.scaled_sq_Y_lt_half_tendsto_zero hFE
  refine ⟨βq, hβq, ?_⟩
  intro β hβ
  obtain ⟨C, hC, hlinear⟩ := S.log_meanZ_le_linear_eventually hFE β
  have hupper := (htail β hβ).const_mul C
  refine squeeze_zero' ?_ ?_ (by simpa using hupper)
  · apply Filter.Eventually.of_forall
    intro n
    exact mul_nonneg (mul_nonneg (by unfold Setting.fluctuationScale; positivity)
      (S.log_meanZ_nonneg β n)) measureReal_nonneg
  · filter_upwards [hlinear] with n hn
    have hs : 0 ≤ S.fluctuationScale n := by
      unfold Setting.fluctuationScale
      positivity
    have hp : 0 ≤ (standardGaussianMeasure (S.N n) q).real
        {g | S.Y β n g < (1 / 2 : ℝ)} := measureReal_nonneg
    have hlog : Real.log (S.meanZ β n) ≤ C * S.fluctuationScale n :=
      hn.trans (mul_le_mul_of_nonneg_left (S.N_le_fluctuationScale n) hC)
    have h := mul_le_mul_of_nonneg_left hlog hs
    have h' := mul_le_mul_of_nonneg_right h hp
    simp only [one_div] at h'
    simp only [one_div]
    change S.fluctuationScale n * Real.log (S.meanZ β n) *
      (standardGaussianMeasure (S.N n) q).real
        {g | S.Y β n g < (2 : ℝ)⁻¹} ≤
      C * (S.fluctuationScale n ^ 2 *
        (standardGaussianMeasure (S.N n) q).real
          {g | S.Y β n g < (2 : ℝ)⁻¹})
    calc
      _ ≤ S.fluctuationScale n * (C * S.fluctuationScale n) *
        (standardGaussianMeasure (S.N n) q).real
          {g | S.Y β n g < (2 : ℝ)⁻¹} := h'
      _ = _ := by ring
private theorem Setting.varianceY_eq_varianceY_pi {q : ℕ}
    (S : Setting q) (β : ℝ) (n : ℕ) :
    variance (S.Y β n) (standardGaussianMeasure (S.N n) q) =
      variance (fun g : InteractionIndex (S.N n) q → ℝ =>
        S.Y β n (WithLp.toLp 2 g))
        (gaussianCouplings (InteractionIndex (S.N n) q)) := by
  change variance (S.Y β n)
    ((gaussianCouplings (InteractionIndex (S.N n) q)).map
      (MeasurableEquiv.toLp 2 (InteractionIndex (S.N n) q → ℝ))) = _
  rw [variance_map_equiv]
  rfl
private theorem Setting.scaled_varianceY_tendsto {q : ℕ}
    (S : Setting q) (hFE : AnnealedInput q S) :
    ∃ βq : ℝ, 0 < βq ∧ ∀ β : ℝ, |β| < βq →
      Tendsto (fun n => S.fluctuationScale n ^ 2 *
        variance (S.Y β n) (standardGaussianMeasure (S.N n) q))
        atTop (𝓝 (limitVariance q hFE.ℓ β : ℝ)) := by
  obtain ⟨βq, hβq, hvar⟩ := S.scaled_varianceY_pi_tendsto hFE
  refine ⟨βq, hβq, ?_⟩
  intro β hβ
  simpa only [S.varianceY_eq_varianceY_pi] using hvar β hβ
private theorem Setting.scaled_varianceY_tendsto_zero {q : ℕ}
    (S : Setting q) (hFE : AnnealedInput q S) :
    ∃ βq : ℝ, 0 < βq ∧ ∀ β : ℝ, |β| < βq →
      Tendsto (fun n => S.fluctuationScale n *
        variance (S.Y β n) (standardGaussianMeasure (S.N n) q))
        atTop (𝓝 0) := by
  obtain ⟨βq, hβq, hvar⟩ := S.scaled_varianceY_tendsto hFE
  refine ⟨βq, hβq, ?_⟩
  intro β hβ
  have hinv := tendsto_inv_atTop_zero.comp S.fluctuationScale_tendsto_atTop
  have h := (hvar β hβ).mul hinv
  have hs : ∀ n, S.fluctuationScale n ≠ 0 := by
    intro n
    have hN : (0 : ℝ) < S.N n := by
      exact_mod_cast lt_of_lt_of_le (by decide : 0 < 4)
        (S.q_ge_four.trans (S.q_le_N n))
    exact pow_ne_zero _ hN.ne'
  convert h using 1
  · funext n
    have hn := hs n
    simp only [Function.comp_apply]
    calc
      _ = S.fluctuationScale n *
          (S.fluctuationScale n * (S.fluctuationScale n)⁻¹) *
          variance (S.Y β n) (standardGaussianMeasure (S.N n) q) := by
            rw [mul_inv_cancel₀ hn, mul_one]
      _ = _ := by ring
  · simp
end SYK.CLT
end
end

set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology
open SYK.GaussianChaos SYK.Probability
open SYK SYK.CLT
namespace SYK.CLT
namespace Setting
theorem _root_.solution {q : ℕ}
    (S : Setting q) (hFE : AnnealedInput q S) :
    ∃ βq : ℝ, 0 < βq ∧ ∀ β : ℝ, |β| < βq →
      Tendsto (fun n => S.fluctuationScale n *
        (∫ g, S.logLinearError β n g ∂standardGaussianMeasure (S.N n) q))
        atTop (𝓝 0) := by
  obtain ⟨rvar, hrvar, hvar⟩ := S.scaled_varianceY_tendsto_zero hFE
  obtain ⟨rtail, hrtail, htail⟩ := S.scaled_log_meanZ_Y_lt_half_tendsto_zero hFE
  refine ⟨min rvar rtail, lt_min hrvar hrtail, ?_⟩
  intro β hβ
  have hβvar : |β| < rvar := lt_of_lt_of_le hβ (min_le_left _ _)
  have hβtail : |β| < rtail := lt_of_lt_of_le hβ (min_le_right _ _)
  have hupper : Tendsto (fun n =>
      2 * (S.fluctuationScale n *
        variance (S.Y β n) (standardGaussianMeasure (S.N n) q)) +
      S.fluctuationScale n * Real.log (S.meanZ β n) *
        (standardGaussianMeasure (S.N n) q).real
          {g | S.Y β n g < (1 / 2 : ℝ)}) atTop (𝓝 0) := by
    simpa using ((hvar β hβvar).const_mul 2).add (htail β hβtail)
  refine squeeze_zero ?_ ?_ hupper
  · intro n
    exact mul_nonneg (by unfold Setting.fluctuationScale; positivity)
      (integral_nonneg fun g => S.logLinearError_nonneg β n g)
  · intro n
    have hs : 0 ≤ S.fluctuationScale n := by
      unfold Setting.fluctuationScale
      positivity
    have h := mul_le_mul_of_nonneg_left
      (S.integral_logLinearError_le_variance_tail β n) hs
    simp only [one_div] at h ⊢
    calc
      _ ≤ S.fluctuationScale n *
        (2 * variance (S.Y β n) (standardGaussianMeasure (S.N n) q) +
          Real.log (S.meanZ β n) *
            (standardGaussianMeasure (S.N n) q).real
              {g | S.Y β n g < (2 : ℝ)⁻¹}) := h
      _ = _ := by ring
end Setting
end SYK.CLT
