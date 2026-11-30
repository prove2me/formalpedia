-- Prove2me | solution 1 for Auto.aux_realErgodicAverage_aestronglyMeasurable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T02:20:50.493519+00:00
-- url     : https://prove2.me/submissions/040fbcac-b1c6-4ec0-abea-c6c2174783a2

module
public import Definitions.hex_0a.hex_fb.Def_LeanNct_Defs
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
public import Definitions.hex_90.hex_1e.Def_LeanNct_Auto_Reduction_VariationSeminorms
public import Definitions.hex_c1.hex_9f.Def_LeanNct_Auto_CalderonTransference
public import Definitions.hex_48.hex_21.Def_LeanNct_Auto_MultilinearInterpolation
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Data.Fin.Tuple.Sort
public import Definitions.hex_a2.hex_9a.Def_LeanNct_Auto_RealToErgodic

set_option autoImplicit true
@[expose] public section
public section
open Auto
universe u
open MeasureTheory Set
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution {X : Type*}
    [MeasurableSpace X] {μ : Measure X} {n : ℕ}
    (S : aux_ErgodicSystem X μ n) (N : ℕ) (f : Fin n → X → ℝ)
    (hf : ∀ i, AEStronglyMeasurable (f i) μ) :
    AEStronglyMeasurable (aux_realErgodicAverage S N f) μ := by
  unfold aux_realErgodicAverage
  change AEStronglyMeasurable ((N : ℝ)⁻¹ • fun x ↦
    ∑ m ∈ Finset.range N, ∏ i, f i ((S.transformation i)^[m] x)) μ
  apply (Finset.aestronglyMeasurable_fun_sum (Finset.range N) ?_).const_smul
  intro m _
  apply Finset.aestronglyMeasurable_fun_prod Finset.univ
  intro i _
  change AEStronglyMeasurable (f i ∘ (S.transformation i)^[m]) μ
  exact (hf i).comp_quasiMeasurePreserving
    ((S.measurePreserving i).iterate m).quasiMeasurePreserving
end Auto
