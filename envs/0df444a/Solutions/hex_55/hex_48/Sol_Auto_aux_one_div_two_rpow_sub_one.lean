-- Prove2me | solution 1 for Auto.aux_one_div_two_rpow_sub_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T02:29:57.029884+00:00
-- url     : https://prove2.me/submissions/ff5a7557-f987-4a42-83fd-b177d2e5d66c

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
theorem _root_.solution (n : ℕ) :
    1 / (2 : ℝ) ^ ((n : ℝ) - 1) = (2 : ℝ) ^ (1 - (n : ℝ)) := by
  rw [show 1 - (n : ℝ) = -((n : ℝ) - 1) by ring,
    Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
  ring
end Auto
