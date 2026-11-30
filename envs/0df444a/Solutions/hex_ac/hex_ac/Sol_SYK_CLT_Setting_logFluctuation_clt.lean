-- Prove2me | solution 1 for SYK.CLT.Setting.logFluctuation_clt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:17:23.636579+00:00
-- url     : https://prove2.me/submissions/dc69ea37-27c3-4bcd-8343-d234db3fffa2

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
public import Theorems.hex_24.hex_d8.Thm_SYK_CLT_Setting_scaled_centered_logLinearError_l1_tendsto_zero
public import Theorems.hex_ff.hex_9d.Thm_SYK_CLT_Setting_Y_zero
public import Theorems.hex_2d.hex_dc.Thm_SYK_CLT_Setting_logFluctuation_eq_relative_sub_centeredError
public import Theorems.hex_b5.hex_f6.Thm_SYK_CLT_Setting_logFluctuation_zero
public import Theorems.hex_44.hex_6d.Thm_SYK_CLT_Setting_logLinearError_integrable
public import Theorems.hex_22.hex_81.Thm_SYK_CLT_Setting_meanLogZ_zero
public import Theorems.hex_f0.hex_15.Thm_SYK_CLT_Setting_meanZ_zero
public import Theorems.hex_c2.hex_65.Thm_SYK_CLT_Setting_partition_moments
public import Theorems.hex_4b.hex_71.Thm_SYK_CLT_Setting_relativeFluctuation_clt
public import Theorems.hex_eb.hex_e8.Thm_SYK_CLT_Setting_relativeFluctuation_zero
public import Theorems.hex_a7.hex_cc.Thm_SYK_CLT_Setting_varianceZ_zero
public import Theorems.hex_29.hex_82.Thm_SYK_CLT_partitionFunction_zero
public import Theorems.hex_48.hex_50.Thm_SYK_CLT_realPartitionFunction_zero
public import Theorems.hex_4c.hex_29.Thm_SYK_CLT_realPartitionFunction_zero_coupling
public import Theorems.hex_16.hex_28.Thm_SYK_MatrixAnalysis_normalizedTraceCLM_apply
public import Theorems.hex_6d.hex_75.Thm_SYK_MatrixAnalysis_normalizedTrace_one
public import Theorems.hex_a2.hex_7b.Thm_SYK_Probability_varying_l1_perturb_clt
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
    ∃ βq : ℝ, 0 < βq ∧ ∀ β : ℝ, |β| < βq → β ≠ 0 →
      TendstoInDistribution (S.logFluctuation β) atTop (fun x : ℝ => x)
        (fun n => standardGaussianMeasure (S.N n) q)
        (gaussianReal 0 (limitVariance q hFE.ℓ β)) := by
  obtain ⟨rrel, hrrel, hrel⟩ := S.relativeFluctuation_clt hFE
  obtain ⟨rerr, hrerr, herr⟩ := S.scaled_centered_logLinearError_l1_tendsto_zero hFE
  refine ⟨min rrel rerr, lt_min hrrel hrerr, ?_⟩
  intro β hβ hβ0
  have hβrel : |β| < rrel := lt_of_lt_of_le hβ (min_le_left _ _)
  have hβerr : |β| < rerr := lt_of_lt_of_le hβ (min_le_right _ _)
  have heq (n : ℕ) (g : CouplingSpace (S.N n) q) :
      S.logFluctuation β n g - S.relativeFluctuation β n g =
        -(S.fluctuationScale n *
          (S.logLinearError β n g -
            ∫ x, S.logLinearError β n x ∂standardGaussianMeasure (S.N n) q)) := by
    rw [S.logFluctuation_eq_relative_sub_centeredError]
    ring
  have hY (n : ℕ) :
      AEMeasurable (S.logFluctuation β n)
        (standardGaussianMeasure (S.N n) q) := by
    have hlog := ((S.partition_moments β n).2.1).aestronglyMeasurable.aemeasurable
    unfold Setting.logFluctuation
    exact (hlog.sub_const _).const_mul _
  have hErrInt (n : ℕ) :
      Integrable (fun g => S.logFluctuation β n g - S.relativeFluctuation β n g)
        (standardGaussianMeasure (S.N n) q) := by
    have hE := ((S.logLinearError_integrable β n).sub
      (integrable_const (∫ x, S.logLinearError β n x
        ∂standardGaussianMeasure (S.N n) q))).const_mul
      (S.fluctuationScale n)
    have hNeg := hE.neg
    exact hNeg.congr (ae_of_all _ fun g => (heq n g).symm)
  have hErr : Tendsto (fun n => ∫ g,
      ‖S.logFluctuation β n g - S.relativeFluctuation β n g‖
        ∂standardGaussianMeasure (S.N n) q) atTop (𝓝 0) := by
    simpa only [heq, norm_neg] using herr β hβerr
  exact varying_l1_perturb_clt
    (fun n => standardGaussianMeasure (S.N n) q)
    (gaussianReal 0 (limitVariance q hFE.ℓ β))
    (S.relativeFluctuation β) (S.logFluctuation β) (fun x : ℝ => x)
    (hrel β hβrel hβ0) hY hErrInt hErr
end Setting
end SYK.CLT
