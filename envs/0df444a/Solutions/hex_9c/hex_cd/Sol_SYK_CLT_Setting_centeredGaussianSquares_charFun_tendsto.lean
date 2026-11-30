-- Prove2me | solution 1 for SYK.CLT.Setting.centeredGaussianSquares_charFun_tendsto
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:11:10.11884+00:00
-- url     : https://prove2.me/submissions/7e0ff420-a640-4b1d-9823-46ac480a858b

module
public import Definitions.hex_12.hex_3d.Def_SYK_CLT_Quadratic_GaussianQuadraticObservable
public import Mathlib.MeasureTheory.Measure.LevyConvergence
public import Mathlib.Probability.Independence.CharacteristicFunction
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Definitions.hex_a2.hex_16.Def_SYK_CLT_Basic
public import Mathlib.Probability.CentralLimitTheorem
public import Definitions.hex_69.hex_93.Def_SYK_CLT_Chaos_SecondChaosAsymptotic
public import Definitions.hex_66.hex_4e.Def_SYK_CLT_Quadratic_GaussianQuadraticCLT
public import Theorems.hex_ff.hex_9d.Thm_SYK_CLT_Setting_Y_zero
public import Theorems.hex_f6.hex_18.Thm_SYK_CLT_Setting_interactionCard_tendsto
public import Theorems.hex_b5.hex_f6.Thm_SYK_CLT_Setting_logFluctuation_zero
public import Theorems.hex_22.hex_81.Thm_SYK_CLT_Setting_meanLogZ_zero
public import Theorems.hex_f0.hex_15.Thm_SYK_CLT_Setting_meanZ_zero
public import Theorems.hex_eb.hex_e8.Thm_SYK_CLT_Setting_relativeFluctuation_zero
public import Theorems.hex_a7.hex_cc.Thm_SYK_CLT_Setting_varianceZ_zero
public import Theorems.hex_8d.hex_ca.Thm_SYK_CLT_centeredGaussianSquare_mean
public import Theorems.hex_4a.hex_a2.Thm_SYK_CLT_centeredGaussianSquare_measurable
public import Theorems.hex_97.hex_9e.Thm_SYK_CLT_centeredGaussianSquare_second_moment
public import Theorems.hex_11.hex_52.Thm_SYK_CLT_normalizedQuadraticSum_measurable
public import Theorems.hex_29.hex_82.Thm_SYK_CLT_partitionFunction_zero
public import Theorems.hex_48.hex_50.Thm_SYK_CLT_realPartitionFunction_zero
public import Theorems.hex_4c.hex_29.Thm_SYK_CLT_realPartitionFunction_zero_coupling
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
private theorem charFun_centeredGaussianSquares {ι : Type*} [Fintype ι]
    (t : ℝ) :
    charFun ((gaussianCouplings ι).map (fun g =>
      (Real.sqrt (Fintype.card ι : ℝ))⁻¹ *
        ∑ i : ι, centeredGaussianSquare (g i))) t =
      (charFun ((gaussianReal 0 1).map centeredGaussianSquare)
        ((Real.sqrt (Fintype.card ι : ℝ))⁻¹ * t)) ^ Fintype.card ι := by
  let μ : ι → Measure ℝ := fun _ => gaussianReal 0 1
  have hindep : iIndepFun (fun i (g : ι → ℝ) => centeredGaussianSquare (g i))
      (Measure.pi μ) :=
    iIndepFun_pi (fun _ => centeredGaussianSquare_measurable.aemeasurable)
  have hmeas (i : ι) : Measurable (fun g : ι → ℝ => centeredGaussianSquare (g i)) :=
    centeredGaussianSquare_measurable.comp (by fun_prop)
  have hsum : Measurable (fun g : ι → ℝ => ∑ i, centeredGaussianSquare (g i)) :=
    Finset.measurable_fun_sum _ (fun i _ => hmeas i)
  have hchar := hindep.charFun_map_fun_sum_eq_prod (fun i => (hmeas i).aemeasurable)
  change charFun ((Measure.pi μ).map (fun g =>
      (Real.sqrt (Fintype.card ι : ℝ))⁻¹ *
        ∑ i : ι, centeredGaussianSquare (g i))) t = _
  rw [charFun_map_mul_comp, hchar]
  case hf => exact hsum.aemeasurable
  have hmap (i : ι) :
      (Measure.pi μ).map (fun g => centeredGaussianSquare (g i)) =
        (gaussianReal 0 1).map centeredGaussianSquare := by
    change (Measure.pi μ).map (centeredGaussianSquare ∘ fun g => g i) = _
    rw [← Measure.map_map centeredGaussianSquare_measurable (by fun_prop)]
    rw [(measurePreserving_eval μ i).map_eq]
  simp_rw [hmap]
  simp
variable {q : ℕ} (S : Setting q)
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
variable {q : ℕ} (S : Setting q)
namespace SYK.CLT
namespace Setting
theorem _root_.solution (t : ℝ) :
    Tendsto (fun n => charFun
      ((gaussianCouplings (InteractionIndex (S.N n) q)).map (fun g =>
        (Real.sqrt (Fintype.card (InteractionIndex (S.N n) q) : ℝ))⁻¹ *
          ∑ i : InteractionIndex (S.N n) q, centeredGaussianSquare (g i))) t) atTop
      (𝓝 (charFun (gaussianReal 0 1) t)) := by
  have ht := (tendsto_charFun_inv_sqrt_mul_pow
    centeredGaussianSquare_measurable.aemeasurable
    centeredGaussianSquare_mean centeredGaussianSquare_second_moment t).comp
      S.interactionCard_tendsto
  simp_rw [charFun_centeredGaussianSquares]
  simpa [charFun_gaussianReal, Function.comp_def, neg_div] using ht
end Setting
end SYK.CLT
