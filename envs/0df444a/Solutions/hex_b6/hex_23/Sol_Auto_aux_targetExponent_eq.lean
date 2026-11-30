-- Prove2me | solution 1 for Auto.aux_targetExponent_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:25:56.766657+00:00
-- url     : https://prove2.me/submissions/57817045-6a08-45cc-9803-a8ef1abe1da0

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
theorem _root_.solution
    {m : ℕ} (p : Fin (m + 1) → ℝ≥0∞) (hp : ∀ i, 1 ≤ p i)
    (hptop : ∀ i, p i ≠ ∞) (i : Fin (m + 1)) :
    Auto.multilinearExponentOfReciprocal (fun j ↦ ((p j)⁻¹).toReal) i = p i := by
  rw [Auto.multilinearExponentOfReciprocal]
  rw [ENNReal.ofReal_inv_of_pos]
  · rw [ENNReal.ofReal_toReal]
    · exact inv_inv _
    · rw [ENNReal.inv_ne_top]
      exact ne_of_gt (lt_of_lt_of_le zero_lt_one (hp i))
  · exact ENNReal.toReal_pos
      (ENNReal.inv_ne_zero.mpr (hptop i))
      (ENNReal.inv_ne_top.mpr (ne_of_gt (lt_of_lt_of_le zero_lt_one (hp i))))
end Auto
