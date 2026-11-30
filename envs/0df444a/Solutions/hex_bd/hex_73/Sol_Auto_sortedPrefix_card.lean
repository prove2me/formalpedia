-- Prove2me | solution 1 for Auto.sortedPrefix_card
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:59:58.4919+00:00
-- url     : https://prove2.me/submissions/634aa884-b685-4454-ac24-d254d71d725d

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
public import Theorems.hex_65.hex_86.Thm_Auto_decreasingSort_bijective

set_option autoImplicit true
@[expose] public section
public section
open Auto
universe u
open MeasureTheory Set
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution {J : ℕ} (d : Fin J → ℝ) (m : Fin J) :
    (sortedPrefix d m).card = m.val + 1 := by
  unfold sortedPrefix
  rw [Finset.card_image_of_injective _ (decreasingSort_bijective d).1, Fin.card_Iic]
end Auto
