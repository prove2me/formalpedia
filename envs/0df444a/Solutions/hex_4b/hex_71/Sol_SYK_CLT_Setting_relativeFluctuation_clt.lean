-- Prove2me | solution 1 for SYK.CLT.Setting.relativeFluctuation_clt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:16:03.498041+00:00
-- url     : https://prove2.me/submissions/430352e4-7465-4bfd-988b-83b69a6aa206

module
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Definitions.hex_a2.hex_16.Def_SYK_CLT_Basic
public import Definitions.hex_5b.hex_1d.Def_SYK_CLT_Limit_RelativeCLT
public import Definitions.hex_45.hex_89.Def_SYK_CLT_Limit_EuclideanRelativeCLT
public import Theorems.hex_87.hex_c0.Thm_SYK_CLT_Setting_relativeFluctuation_memLp
public import Theorems.hex_6d.hex_3f.Thm_SYK_CLT_limitVariance_eq_scaledCoefficient_sq
public import Theorems.hex_ff.hex_9d.Thm_SYK_CLT_Setting_Y_zero
public import Theorems.hex_b5.hex_f6.Thm_SYK_CLT_Setting_logFluctuation_zero
public import Theorems.hex_22.hex_81.Thm_SYK_CLT_Setting_meanLogZ_zero
public import Theorems.hex_f0.hex_15.Thm_SYK_CLT_Setting_meanZ_zero
public import Theorems.hex_d9.hex_2d.Thm_SYK_CLT_Setting_relativeFluctuation_pi_clt
public import Theorems.hex_eb.hex_e8.Thm_SYK_CLT_Setting_relativeFluctuation_zero
public import Theorems.hex_a7.hex_cc.Thm_SYK_CLT_Setting_varianceZ_zero
public import Theorems.hex_4a.hex_a2.Thm_SYK_CLT_centeredGaussianSquare_measurable
public import Theorems.hex_11.hex_52.Thm_SYK_CLT_normalizedQuadraticSum_measurable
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
open scoped Topology
open SYK.GaussianChaos
namespace SYK.CLT
private theorem Setting.relativeFluctuation_law {q : ℕ} (S : Setting q)
    (β : ℝ) (n : ℕ) :
    (standardGaussianMeasure (S.N n) q).map (S.relativeFluctuation β n) =
      (gaussianCouplings (InteractionIndex (S.N n) q)).map
        (fun g => S.relativeFluctuation β n (WithLp.toLp 2 g)) := by
  let ι := InteractionIndex (S.N n) q
  have hrel := (S.relativeFluctuation_memLp β n).aestronglyMeasurable.aemeasurable
  change AEMeasurable (S.relativeFluctuation β n)
    ((gaussianCouplings ι).map (MeasurableEquiv.toLp 2 (ι → ℝ))) at hrel
  change ((gaussianCouplings ι).map
    (MeasurableEquiv.toLp 2 (ι → ℝ))).map (S.relativeFluctuation β n) = _
  rw [AEMeasurable.map_map_of_aemeasurable hrel
    (MeasurableEquiv.toLp 2 (ι → ℝ)).measurable.aemeasurable]
  rfl
private theorem gaussian_scaled_limit_law
    (q : ℕ) (ℓ : ℝ → ℝ) (β : ℝ) :
    (gaussianReal 0 1).map
      (fun x : ℝ => (β * deriv ℓ β * Real.sqrt ((q.factorial : ℝ) / 2)) * x) =
      gaussianReal 0 (limitVariance q ℓ β) := by
  rw [gaussianReal_map_const_mul]
  congr 1
  · ring
  · apply NNReal.coe_injective
    simp only [mul_one, NNReal.coe_mk]
    exact (limitVariance_eq_scaledCoefficient_sq q ℓ β).symm
end SYK.CLT
end
end

set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology
open SYK.GaussianChaos
open SYK SYK.CLT
namespace SYK.CLT
namespace Setting
theorem _root_.solution {q : ℕ} (S : Setting q)
    (hFE : AnnealedInput q S) :
    ∃ βq : ℝ, 0 < βq ∧ ∀ β : ℝ, |β| < βq → β ≠ 0 →
      TendstoInDistribution (S.relativeFluctuation β) atTop
        (fun x : ℝ => x)
        (fun n => standardGaussianMeasure (S.N n) q)
        (gaussianReal 0 (limitVariance q hFE.ℓ β)) := by
  obtain ⟨βq, hβq, hpi⟩ := S.relativeFluctuation_pi_clt hFE
  refine ⟨βq, hβq, ?_⟩
  intro β hβ hβ0
  have h := (hpi β hβ hβ0).tendsto
  refine ⟨?_, ?_, ?_⟩
  · intro n
    exact (S.relativeFluctuation_memLp β n).aestronglyMeasurable.aemeasurable
  · fun_prop
  · have hLaw (n : ℕ) := S.relativeFluctuation_law β n
    have hLim := gaussian_scaled_limit_law q hFE.ℓ β
    simpa only [← hLaw, hLim, Measure.map_id'] using h
end Setting
end SYK.CLT
