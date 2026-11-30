-- Prove2me | solution 1 for Auto.ct_kernel_eq_of_ne_one
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-11-30T02:13:06.570844+00:00
-- url     : https://prove2.me/submissions/0d58cfc9-43c9-4e5e-80ff-0d17176a8959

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

theorem solution (x : ℝ) (hx : x ≠ 1) :
    Auto.ctUnitIntervalKernel x = unitIntervalKernel x := by
  unfold Auto.ctUnitIntervalKernel unitIntervalKernel
  have hmem : x ∈ Ico (0 : ℝ) 1 ↔ x ∈ Icc (0 : ℝ) 1 := by
    simp only [mem_Ico, mem_Icc]
    exact ⟨fun h => ⟨h.1, h.2.le⟩, fun h => ⟨h.1, lt_of_le_of_ne h.2 hx⟩⟩
  by_cases h : x ∈ Ico (0 : ℝ) 1
  · rw [indicator_of_mem h, indicator_of_mem (hmem.mp h)]
  · rw [indicator_of_notMem h, indicator_of_notMem (mt hmem.mpr h)]
