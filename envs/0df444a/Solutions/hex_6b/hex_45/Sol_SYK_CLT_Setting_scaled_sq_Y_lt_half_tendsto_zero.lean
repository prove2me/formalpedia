-- Prove2me | solution 1 for SYK.CLT.Setting.scaled_sq_Y_lt_half_tendsto_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:15:18.260604+00:00
-- url     : https://prove2.me/submissions/1329c7ca-22a3-41b7-af07-6bf6bb87ea4d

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
public import Theorems.hex_a7.hex_be.Thm_SYK_CLT_Setting_Y_lt_half_le_moments
public import Theorems.hex_ff.hex_9d.Thm_SYK_CLT_Setting_Y_zero
public import Theorems.hex_b5.hex_f6.Thm_SYK_CLT_Setting_logFluctuation_zero
public import Theorems.hex_22.hex_81.Thm_SYK_CLT_Setting_meanLogZ_zero
public import Theorems.hex_f0.hex_15.Thm_SYK_CLT_Setting_meanZ_zero
public import Theorems.hex_eb.hex_e8.Thm_SYK_CLT_Setting_relativeFluctuation_zero
public import Theorems.hex_12.hex_a0.Thm_SYK_CLT_Setting_scaled_higherChaosRemainderLp_norm_tendsto_zero
public import Theorems.hex_48.hex_d0.Thm_SYK_CLT_Setting_secondChaosScaledCoefficient_tendsto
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
private theorem Setting.unscaledQuadraticCoefficient_tendsto_zero {q : ℕ}
    (S : Setting q) (hFE : AnnealedInput q S) (β : ℝ) :
    Tendsto (fun n =>
      β * deriv (fun b => Real.log (S.meanZ b n)) β /
        Real.sqrt (2 * (Nat.choose (S.N n) q : ℝ)))
      atTop (𝓝 0) := by
  have hscaled := S.secondChaosScaledCoefficient_tendsto hFE β
  have hinv := tendsto_inv_atTop_zero.comp S.fluctuationScale_tendsto_atTop
  have h := hscaled.mul hinv
  have hzero : Tendsto (fun n => S.fluctuationScale n *
      (β * deriv (fun b => Real.log (S.meanZ b n)) β /
        Real.sqrt (2 * (Nat.choose (S.N n) q : ℝ))) *
        (S.fluctuationScale n)⁻¹) atTop (𝓝 0) := by
    simpa [Function.comp_def] using h
  apply hzero.congr'
  apply Filter.Eventually.of_forall
  intro n
  have hs : S.fluctuationScale n ≠ 0 := by
    have hN : (0 : ℝ) < S.N n := by
      exact_mod_cast lt_of_lt_of_le (by decide : 0 < 4)
        (S.q_ge_four.trans (S.q_le_N n))
    unfold Setting.fluctuationScale
    exact pow_ne_zero _ hN.ne'
  simp only [Function.comp_apply] at *
  calc
    S.fluctuationScale n *
        (β * deriv (fun b => Real.log (S.meanZ b n)) β /
          Real.sqrt (2 * (Nat.choose (S.N n) q : ℝ))) *
        (S.fluctuationScale n)⁻¹ =
        (β * deriv (fun b => Real.log (S.meanZ b n)) β /
          Real.sqrt (2 * (Nat.choose (S.N n) q : ℝ))) *
          (S.fluctuationScale n * (S.fluctuationScale n)⁻¹) := by ring
    _ = _ := by rw [mul_inv_cancel₀ hs, mul_one]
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
      Tendsto (fun n => S.fluctuationScale n ^ 2 *
        (standardGaussianMeasure (S.N n) q).real
          {g | S.Y β n g < (1 / 2 : ℝ)}) atTop (𝓝 0) := by
  obtain ⟨βq, hβq, hrem⟩ := S.scaled_higherChaosRemainderLp_norm_tendsto_zero
  refine ⟨βq, hβq, ?_⟩
  intro β hβ
  let c : ℕ → ℝ := fun n =>
    β * deriv (fun b => Real.log (S.meanZ b n)) β /
      Real.sqrt (2 * (Nat.choose (S.N n) q : ℝ))
  have hcScaled : Tendsto (fun n => S.fluctuationScale n * c n) atTop
      (𝓝 (β * deriv hFE.ℓ β * Real.sqrt ((q.factorial : ℝ) / 2))) := by
    simpa only [c] using S.secondChaosScaledCoefficient_tendsto hFE β
  have hcZero : Tendsto c atTop (𝓝 0) := by
    simpa only [c] using S.unscaledQuadraticCoefficient_tendsto_zero hFE β
  have hlead : Tendsto (fun n => S.fluctuationScale n ^ 2 * c n ^ 4)
      atTop (𝓝 0) := by
    have h := (hcScaled.pow 2).mul (hcZero.pow 2)
    have hzero : Tendsto (fun n => (S.fluctuationScale n * c n) ^ 2 *
        c n ^ 2) atTop (𝓝 0) := by simpa using h
    apply hzero.congr'
    filter_upwards [] with n
    ring
  have hrem2 : Tendsto (fun n => S.fluctuationScale n ^ 2 *
      ‖S.higherChaosRemainderLp β n‖ ^ 2) atTop (𝓝 0) := by
    have h := (hrem β hβ).pow 2
    have hzero : Tendsto (fun n =>
        ‖S.fluctuationScale n • S.higherChaosRemainderLp β n‖ ^ 2)
        atTop (𝓝 0) := by simpa using h
    apply hzero.congr'
    filter_upwards [] with n
    have hs : 0 ≤ S.fluctuationScale n := by
      unfold Setting.fluctuationScale
      positivity
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs]
    ring
  have hUpper : Tendsto (fun n =>
      3840 * (S.fluctuationScale n ^ 2 * c n ^ 4) +
        16 * (S.fluctuationScale n ^ 2 *
          ‖S.higherChaosRemainderLp β n‖ ^ 2)) atTop (𝓝 0) := by
    simpa using (hlead.const_mul 3840).add (hrem2.const_mul 16)
  refine squeeze_zero ?_ ?_ hUpper
  · intro n
    exact mul_nonneg (sq_nonneg _) measureReal_nonneg
  · intro n
    have htail := S.Y_lt_half_le_moments β n
    have hs : 0 ≤ S.fluctuationScale n ^ 2 := sq_nonneg _
    have hmul := mul_le_mul_of_nonneg_left htail hs
    calc
      S.fluctuationScale n ^ 2 *
          (standardGaussianMeasure (S.N n) q).real
            {g | S.Y β n g < (1 / 2 : ℝ)} ≤
          S.fluctuationScale n ^ 2 *
            (3840 * c n ^ 4 +
              16 * ‖S.higherChaosRemainderLp β n‖ ^ 2) := by
                simpa only [c] using hmul
      _ = 3840 * (S.fluctuationScale n ^ 2 * c n ^ 4) +
          16 * (S.fluctuationScale n ^ 2 *
            ‖S.higherChaosRemainderLp β n‖ ^ 2) := by ring
end Setting
end SYK.CLT
