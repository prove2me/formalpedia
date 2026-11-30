-- Prove2me | solution 1 for Auto.aux_nCT_multipleErgodicAverage_eq_aux_ergodicAverage
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:28:01.638071+00:00
-- url     : https://prove2.me/submissions/9e364179-7733-4090-a896-501c47d87dbe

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
public import Theorems.hex_76.hex_3c.Thm_Auto_aux_packLpCMLM_apply
attribute [local simp] Auto.aux_packLpCMLM_apply



set_option autoImplicit true
@[expose] public section
public section
open Auto
universe u
open MeasureTheory Set
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution
    {X : Type u} [MeasurableSpace X] {μ : Measure X} {n N : ℕ}
    (S : aux_ErgodicSystem X μ n) (f : Fin n → X → ℂ) :
    nCT.multipleErgodicAverage f S.transformation N = aux_ergodicAverage S N f := by
  funext x
  cases N with
  | zero =>
    unfold nCT.multipleErgodicAverage aux_ergodicAverage
    simp
  | succ N =>
    unfold nCT.multipleErgodicAverage aux_ergodicAverage
    simp only [Finset.sum_fin_eq_sum_range]
    congr 1
    · exact Complex.ofReal_inv _
    · apply Finset.sum_congr rfl
      intro i hi
      simp only [Finset.mem_range] at hi
      simp [hi]
end Auto
