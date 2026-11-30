-- Prove2me | solution 1 for SYK.CLT.Setting.standardizedFluctuation_clt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:16:48.935348+00:00
-- url     : https://prove2.me/submissions/e0498cdc-195b-40d1-a862-131726560eb1

module
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Definitions.hex_a2.hex_16.Def_SYK_CLT_Basic
public import Definitions.hex_45.hex_89.Def_SYK_CLT_Limit_EuclideanRelativeCLT
public import Definitions.hex_d2.hex_2f.Def_SYK_CLT_Limit_FiniteVariancePositivity
public import Definitions.hex_9f.hex_b9.Def_SYK_CLT_Limit_QuadraticGaussianVariance
public import Definitions.hex_07.hex_23.Def_SYK_Probability_DistributionTransfer
public import Definitions.hex_4b.hex_cf.Def_SYK_CLT_Limit_StandardizedCLT
public import Theorems.hex_ff.hex_9d.Thm_SYK_CLT_Setting_Y_zero
public import Theorems.hex_b5.hex_f6.Thm_SYK_CLT_Setting_logFluctuation_zero
public import Theorems.hex_22.hex_81.Thm_SYK_CLT_Setting_meanLogZ_zero
public import Theorems.hex_f0.hex_15.Thm_SYK_CLT_Setting_meanZ_zero
public import Theorems.hex_c2.hex_65.Thm_SYK_CLT_Setting_partition_moments
public import Theorems.hex_4b.hex_71.Thm_SYK_CLT_Setting_relativeFluctuation_clt
public import Theorems.hex_87.hex_c0.Thm_SYK_CLT_Setting_relativeFluctuation_memLp
public import Theorems.hex_eb.hex_e8.Thm_SYK_CLT_Setting_relativeFluctuation_zero
public import Theorems.hex_ef.hex_7c.Thm_SYK_CLT_Setting_scaled_varianceZ_over_mean_sq_tendsto
public import Theorems.hex_18.hex_53.Thm_SYK_CLT_Setting_varianceZ_pos_of_ne_zero
public import Theorems.hex_a7.hex_cc.Thm_SYK_CLT_Setting_varianceZ_zero
public import Theorems.hex_4a.hex_a2.Thm_SYK_CLT_centeredGaussianSquare_measurable
public import Theorems.hex_0d.hex_fc.Thm_SYK_CLT_limitVariance_pos_of_ne_zero
public import Theorems.hex_11.hex_52.Thm_SYK_CLT_normalizedQuadraticSum_measurable
public import Theorems.hex_29.hex_82.Thm_SYK_CLT_partitionFunction_zero
public import Theorems.hex_48.hex_50.Thm_SYK_CLT_realPartitionFunction_zero
public import Theorems.hex_4c.hex_29.Thm_SYK_CLT_realPartitionFunction_zero_coupling
public import Theorems.hex_16.hex_28.Thm_SYK_MatrixAnalysis_normalizedTraceCLM_apply
public import Theorems.hex_6d.hex_75.Thm_SYK_MatrixAnalysis_normalizedTrace_one
public import Theorems.hex_1c.hex_51.Thm_SYK_Probability_tendstoInDistribution_mul_coeff
public import Theorems.hex_80.hex_c4.Thm_SYK_gibbsOperator_zero
public import Theorems.hex_cf.hex_27.Thm_SYK_length_orderedIndices
public import Theorems.hex_c4.hex_2e.Thm_SYK_normalizedHamiltonian_zero
public import Theorems.hex_71.hex_ee.Thm_SYK_normalizedTrace_one
public import Theorems.hex_63.hex_2c.Thm_SYK_partitionFunction_zero
public import Theorems.hex_5d.hex_7b.Thm_SYK_standardGaussianMeasure_eq_onEuclidean
attribute [local fun_prop] SYK.CLT.centeredGaussianSquare_measurable
attribute [local fun_prop] SYK.CLT.normalizedQuadraticSum_measurable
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
open scoped Topology NNReal
open SYK.Probability
namespace SYK.CLT
private theorem Setting.standardizedFluctuation_eq_multiplier {q : ℕ} (S : Setting q)
    (β : ℝ) (hβ : β ≠ 0) (n : ℕ)
    (g : CouplingSpace (S.N n) q) :
    S.standardizedFluctuation β n g =
      (Real.sqrt (S.fluctuationScale n ^ 2 * S.varianceZ β n /
        S.meanZ β n ^ 2))⁻¹ * S.relativeFluctuation β n g := by
  have hs : 0 < S.fluctuationScale n := by
    have hN : (0 : ℝ) < S.N n := by
      exact_mod_cast lt_of_lt_of_le (by decide : 0 < 4)
        (S.q_ge_four.trans (S.q_le_N n))
    unfold Setting.fluctuationScale
    positivity
  have hv : 0 < S.varianceZ β n := S.varianceZ_pos_of_ne_zero β hβ n
  have hm : 0 < S.meanZ β n := (S.partition_moments β n).2.2
  have hsqrt : Real.sqrt (S.fluctuationScale n ^ 2 * S.varianceZ β n /
        S.meanZ β n ^ 2) =
      S.fluctuationScale n * Real.sqrt (S.varianceZ β n) / S.meanZ β n := by
    have harg : S.fluctuationScale n ^ 2 * S.varianceZ β n /
        S.meanZ β n ^ 2 =
        (S.fluctuationScale n * Real.sqrt (S.varianceZ β n) /
          S.meanZ β n) ^ 2 := by
      rw [div_pow, mul_pow, Real.sq_sqrt hv.le]
    rw [harg, Real.sqrt_sq (by positivity)]
  rw [hsqrt]
  unfold Setting.standardizedFluctuation Setting.relativeFluctuation Setting.Y
  field_simp [ne_of_gt hs, ne_of_gt hm, ne_of_gt (Real.sqrt_pos.mpr hv)]
private theorem gaussian_normalized_limit_law (v : ℝ≥0) (hv : 0 < v) :
    (gaussianReal 0 v).map
      (fun x : ℝ => (Real.sqrt (v : ℝ))⁻¹ * x) = gaussianReal 0 1 := by
  rw [gaussianReal_map_const_mul]
  congr 1
  · ring
  · apply NNReal.coe_injective
    change (Real.sqrt (v : ℝ))⁻¹ ^ 2 * (v : ℝ) = 1
    rw [inv_pow, Real.sq_sqrt (by positivity)]
    exact inv_mul_cancel₀ (by exact_mod_cast hv.ne')
end SYK.CLT
end
end

set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal
open SYK.Probability
open SYK SYK.CLT
namespace SYK.CLT
namespace Setting
theorem _root_.solution {q : ℕ} (S : Setting q)
    (hFE : AnnealedInput q S) :
    ∃ βq : ℝ, 0 < βq ∧ ∀ β : ℝ, |β| < βq → β ≠ 0 →
      TendstoInDistribution (S.standardizedFluctuation β) atTop
        (fun x : ℝ => x) (fun n => standardGaussianMeasure (S.N n) q)
        (gaussianReal 0 1) := by
  obtain ⟨rrel, hrrel, hrel⟩ := S.relativeFluctuation_clt hFE
  obtain ⟨rvar, hrvar, hvar⟩ := S.scaled_varianceZ_over_mean_sq_tendsto hFE
  refine ⟨min rrel rvar, lt_min hrrel hrvar, ?_⟩
  intro β hβ hβ0
  have hβrel : |β| < rrel := lt_of_lt_of_le hβ (min_le_left _ _)
  have hβvar : |β| < rvar :=
    lt_of_lt_of_le hβ (min_le_right _ _)
  let v := limitVariance q hFE.ℓ β
  have hv : 0 < v := limitVariance_pos_of_ne_zero hFE β hβ0
  let a (n : ℕ) := (Real.sqrt (S.fluctuationScale n ^ 2 *
      S.varianceZ β n / S.meanZ β n ^ 2))⁻¹
  have ha : Tendsto a atTop (𝓝 (Real.sqrt (v : ℝ))⁻¹) :=
    ((hvar β hβvar).sqrt).inv₀
      (ne_of_gt (Real.sqrt_pos.mpr (by exact_mod_cast hv)))
  have hm := tendstoInDistribution_mul_coeff
    (fun n => standardGaussianMeasure (S.N n) q)
    (gaussianReal 0 v)
    (S.relativeFluctuation β) (fun x : ℝ => x) (hrel β hβrel hβ0)
    a (Real.sqrt (v : ℝ))⁻¹ ha
  have hLaw (n : ℕ) :
      (standardGaussianMeasure (S.N n) q).map
        (S.standardizedFluctuation β n) =
      (standardGaussianMeasure (S.N n) q).map
        (fun g => a n * S.relativeFluctuation β n g) := by
    congr 1
    funext g
    exact S.standardizedFluctuation_eq_multiplier β hβ0 n g
  refine ⟨?_, by fun_prop, ?_⟩
  · intro n
    have heq : S.standardizedFluctuation β n =
        fun g => a n * S.relativeFluctuation β n g := by
      funext g
      exact S.standardizedFluctuation_eq_multiplier β hβ0 n g
    rw [heq]
    exact aemeasurable_const.mul (S.relativeFluctuation_memLp β n).aestronglyMeasurable.aemeasurable
  · simpa only [hLaw, id_eq, gaussian_normalized_limit_law v hv,
      Measure.map_id'] using hm.tendsto
end Setting
end SYK.CLT
