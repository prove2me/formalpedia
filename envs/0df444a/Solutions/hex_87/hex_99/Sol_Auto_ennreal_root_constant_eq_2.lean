-- Prove2me | solution 2 for Auto.ennreal_root_constant_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T02:01:09.903136+00:00
-- url     : https://prove2.me/submissions/1b3abfd8-e255-488e-9735-1e29b6d80506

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
theorem _root_.solution {C q r : ℝ} (hC : 0 ≤ C) (hq : 0 ≤ q)
    (hr : 0 < r) :
    (ENNReal.ofReal (C ^ r * q)) ^ r⁻¹ =
      ENNReal.ofReal (C * q ^ (1 / r)) := by
  rw [ENNReal.ofReal_rpow_of_nonneg]
  · rw [Real.mul_rpow (Real.rpow_nonneg hC _) hq,
      Real.rpow_rpow_inv hC hr.ne']
    congr 1
    rw [one_div]
  · exact mul_nonneg (Real.rpow_nonneg hC _) hq
  · exact inv_nonneg.mpr hr.le
end Auto
