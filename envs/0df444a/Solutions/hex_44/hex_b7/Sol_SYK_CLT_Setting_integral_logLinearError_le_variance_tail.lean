-- Prove2me | solution 1 for SYK.CLT.Setting.integral_logLinearError_le_variance_tail
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:37:08.986461+00:00
-- url     : https://prove2.me/submissions/85225e88-793a-44d1-9ff2-9d9a02862d15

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
public import Theorems.hex_02.hex_77.Thm_SYK_CLT_Setting_Y_memLp
public import Theorems.hex_ff.hex_9d.Thm_SYK_CLT_Setting_Y_zero
public import Theorems.hex_7e.hex_02.Thm_SYK_CLT_Setting_integral_Y
public import Theorems.hex_b5.hex_f6.Thm_SYK_CLT_Setting_logFluctuation_zero
public import Theorems.hex_44.hex_6d.Thm_SYK_CLT_Setting_logLinearError_integrable
public import Theorems.hex_d6.hex_19.Thm_SYK_CLT_Setting_logLinearError_le_log_meanZ_of_lt_half
public import Theorems.hex_9a.hex_8e.Thm_SYK_CLT_Setting_logLinearError_le_sq_of_half_le
public import Theorems.hex_22.hex_81.Thm_SYK_CLT_Setting_meanLogZ_zero
public import Theorems.hex_f0.hex_15.Thm_SYK_CLT_Setting_meanZ_zero
public import Theorems.hex_eb.hex_e8.Thm_SYK_CLT_Setting_relativeFluctuation_zero
public import Theorems.hex_a7.hex_cc.Thm_SYK_CLT_Setting_varianceZ_zero
public import Theorems.hex_29.hex_82.Thm_SYK_CLT_partitionFunction_zero
public import Theorems.hex_55.hex_78.Thm_SYK_CLT_realPartitionFunction_continuous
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
    (S : Setting q) (β : ℝ) (n : ℕ) :
    (∫ g, S.logLinearError β n g ∂standardGaussianMeasure (S.N n) q) ≤
      2 * variance (S.Y β n) (standardGaussianMeasure (S.N n) q) +
      Real.log (S.meanZ β n) *
        (standardGaussianMeasure (S.N n) q).real
          {g | S.Y β n g < (1 / 2 : ℝ)} := by
  let μ := standardGaussianMeasure (S.N n) q
  let bad : Set (CouplingSpace (S.N n) q) :=
    {g | S.Y β n g < (1 / 2 : ℝ)}
  have hcont : Continuous (S.Y β n) := by
    unfold Setting.Y Setting.Z
    exact (realPartitionFunction_continuous (S.params n) (S.majorana n) β).div_const _
  have hbad : MeasurableSet bad := hcont.measurable measurableSet_Iio
  have hsq : Integrable (fun g => (S.Y β n g - 1) ^ 2) μ :=
    ((S.Y_memLp β n).sub (memLp_const (1 : ℝ))).integrable_sq
  have hbound : Integrable (fun g =>
      2 * (S.Y β n g - 1) ^ 2 +
        bad.indicator (fun _ => Real.log (S.meanZ β n)) g) μ :=
    hsq.const_mul 2 |>.add ((integrable_const _).indicator hbad)
  have hpoint (g : CouplingSpace (S.N n) q) :
      S.logLinearError β n g ≤
        2 * (S.Y β n g - 1) ^ 2 +
          bad.indicator (fun _ => Real.log (S.meanZ β n)) g := by
    by_cases hg : g ∈ bad
    · have hlog := S.logLinearError_le_log_meanZ_of_lt_half β n g hg
      simp only [Set.indicator_of_mem hg]
      nlinarith [sq_nonneg (S.Y β n g - 1)]
    · have hhalf : (1 / 2 : ℝ) ≤ S.Y β n g := by
        simp only [bad, Set.mem_setOf_eq, not_lt] at hg
        exact hg
      simpa only [Set.indicator_of_notMem hg, add_zero] using
        S.logLinearError_le_sq_of_half_le β n g hhalf
  have hmono := integral_mono (S.logLinearError_integrable β n) hbound hpoint
  have hvar : variance (S.Y β n) μ =
      ∫ g, (S.Y β n g - 1) ^ 2 ∂μ := by
    rw [variance_eq_integral (S.Y_memLp β n).aestronglyMeasurable.aemeasurable,
      S.integral_Y]
  dsimp only [μ] at hvar
  rw [integral_add (hsq.const_mul 2) ((integrable_const _).indicator hbad),
    integral_const_mul, integral_indicator_const _ hbad] at hmono
  simpa only [hvar, smul_eq_mul, mul_comm] using hmono
end Setting
end SYK.CLT
