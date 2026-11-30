-- Prove2me | solution 2 for Auto.ct_kernel_eq_of_ne_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T02:21:23.541963+00:00
-- url     : https://prove2.me/submissions/9272b6ea-72aa-4fa3-acb0-1dff3fb7d196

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
theorem _root_.solution (x : ℝ) (hx : x ≠ 1) :
    Auto.ctUnitIntervalKernel x = unitIntervalKernel x := by
  unfold Auto.ctUnitIntervalKernel unitIntervalKernel
  by_cases h : x ∈ Ico (0 : ℝ) 1
  · have h' : x ∈ Icc (0 : ℝ) 1 := ⟨h.1, h.2.le⟩
    simp [h, h']
  · have h' : x ∉ Icc (0 : ℝ) 1 := by
      intro hx'
      apply h
      exact ⟨hx'.1, lt_of_le_of_ne hx'.2 hx⟩
    simp [h, h']
end Auto
