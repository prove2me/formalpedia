-- Prove2me | solution 1 for ChannelCapacity.Kernel.ContinuousPositiveDensity.row_absolutelyContinuous_ref
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-20T21:42:48.245175+00:00
-- url     : https://prove2.me/submissions/63124424-136f-466e-933a-8d7304f964d2

module
public import Definitions.hex_a8.hex_c3.Def_LeanPool_ChannelCapacity_Capacity
public import Definitions.hex_91.hex_8a.Def_LeanPool_ChannelCapacity_ChainRule
public import Definitions.hex_a1.hex_bf.Def_LeanPool_ChannelCapacity_KernelCompositionKullbackLeibler
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Definitions.hex_21.hex_81.Def_LeanPool_ChannelCapacity_Discharged
public import Theorems.hex_19.hex_d8.Thm_ChannelCapacity_Kernel_ContinuousPositiveDensity_row_eq_withDensity
public import Theorems.hex_64.hex_89.Thm_ChannelCapacity_Kernel_priorPushforward_dirac
public import Theorems.hex_ab.hex_ac.Thm_ChannelCapacity_Kernel_priorPushforward_id
public import Theorems.hex_2f.hex_fe.Thm_ChannelCapacity_independentJointLaw_toMeasure
public import Theorems.hex_fb.hex_62.Thm_ChannelCapacity_jointLaw_toMeasure
public import Theorems.hex_4f.hex_f9.Thm_ChannelCapacity_outputPrior_toMeasure
public import Theorems.hex_84.hex_14.Thm_ProbabilityMeasure_convexCombination_toMeasure
attribute [local simp] ChannelCapacity.Kernel.priorPushforward_dirac
attribute [local simp] ChannelCapacity.Kernel.priorPushforward_id
attribute [local simp] ChannelCapacity.independentJointLaw_toMeasure
attribute [local simp] ChannelCapacity.jointLaw_toMeasure
attribute [local simp] ChannelCapacity.outputPrior_toMeasure
attribute [local simp] ProbabilityMeasure.convexCombination_toMeasure



set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory
open ProbabilityTheory
open scoped ENNReal
open ChannelCapacity
variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
variable [TopologicalSpace α] [TopologicalSpace β]
open ChannelCapacity.Kernel
open ChannelCapacity.Kernel.ContinuousPositiveDensity
variable {k : Kernel α β} [IsMarkovKernel k] [OpensMeasurableSpace α] {ν : Measure β}
namespace ChannelCapacity.Kernel.ContinuousPositiveDensity
theorem _root_.solution (h : ContinuousPositiveDensity k ν) (a : α) :
    k a ≪ ν := by
  rw [h.row_eq_withDensity a]
  simpa using MeasureTheory.withDensity_absolutelyContinuous ν
    (fun b => (h.density a b : ENNReal))
end ChannelCapacity.Kernel.ContinuousPositiveDensity
