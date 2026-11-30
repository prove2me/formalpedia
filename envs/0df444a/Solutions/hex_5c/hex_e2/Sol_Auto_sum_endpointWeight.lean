-- Prove2me | solution 1 for Auto.sum_endpointWeight
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T02:04:39.148873+00:00
-- url     : https://prove2.me/submissions/5ae3dfa8-6610-404a-a414-fe457c804e90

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
public import Theorems.hex_c6.hex_3a.Thm_Auto_endpointWeight_succ

set_option autoImplicit true
@[expose] public section
public section
open Auto
universe u
open MeasureTheory Set
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution : ∀ m : ℕ, 1 ≤ m →
    (∑ i, endpointWeight m i) = 2 ^ m
  | 0, hm => by omega
  | 1, _ => by norm_num [endpointWeight]
  | m + 2, _ => by
    rw [Fin.sum_univ_succ]
    rw [endpointWeight_zero]
    simp_rw [endpointWeight_succ]
    rw [solution (m + 1) (by omega), pow_succ]
    calc
      2 ^ m * 2 + 2 ^ m * 2 = 2 ^ m * (2 * 2) := by ring
      _ = 2 ^ m * 2 ^ 2 := by norm_num
      _ = 2 ^ (m + 2) := (pow_add _ _ _).symm
end Auto
