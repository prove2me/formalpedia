-- Prove2me | solution 1 for Auto.sum_endpointWeight_of_zero_mem
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T02:05:59.650888+00:00
-- url     : https://prove2.me/submissions/c050faf4-06ce-4c5f-b7c4-3d449c26ae99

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
public import Theorems.hex_7d.hex_88.Thm_Auto_endpointWeight_zero
public import Theorems.hex_f0.hex_61.Thm_Auto_sum_tail_endpointWeight

set_option autoImplicit true
@[expose] public section
public section
open Auto
universe u
open MeasureTheory Set
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution (m : ℕ) (I : Finset (Fin (m + 2)))
    (h0 : 0 ∈ I) :
    ∑ i ∈ I, endpointWeight (m + 2) i =
      2 ^ (m + 1) + ∑ i ∈ tailOf (m + 1) I, endpointWeight (m + 1) i := by
  rw [← Finset.sum_erase_add I (endpointWeight (m + 2)) h0, endpointWeight_zero,
    ← sum_tail_endpointWeight]
  omega
end Auto
