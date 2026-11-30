-- Prove2me | solution 1 for Auto.endpointReciprocalVector_lower
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T02:07:57.755149+00:00
-- url     : https://prove2.me/submissions/8a8064fe-8555-47d5-9ea3-4752b5534369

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
public import Theorems.hex_58.hex_66.Thm_Auto_lower_endpointWeight

set_option autoImplicit true
@[expose] public section
public section
open Auto
universe u
open MeasureTheory Set
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution (m : ℕ) (hm : 1 ≤ m)
    (I : Finset (Fin m)) (hI : I.Nonempty) :
    (2 : ℝ) ^ I.card / (2 : ℝ) ^ (m + 1) ≤
      ∑ i ∈ I, endpointReciprocalVector m i := by
  unfold endpointReciprocalVector
  rw [← Finset.sum_div, ← Nat.cast_sum]
  apply (div_le_div_iff_of_pos_right (by positivity)).mpr
  exact_mod_cast lower_endpointWeight m hm I hI
end Auto
