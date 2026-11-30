-- Prove2me | solution 2 for Auto.aux_mainBumpOneLongTwo_sum_range_two_mul_add_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:26:44.371608+00:00
-- url     : https://prove2.me/submissions/cff50dbf-99fa-4460-9011-9364cc97d347

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
public import Theorems.hex_c6.hex_29.Thm_Auto_aux_mainBumpOneLongTwo_sum_range_two_mul

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution
    {M : Type*} [AddCommMonoid M] (q : ℕ → M) (K : ℕ) :
    (∑ j ∈ Finset.range (2 * K + 1), q j) =
      (∑ j ∈ Finset.range (K + 1), q (2 * j)) +
        ∑ j ∈ Finset.range K, q (2 * j + 1) := by
  rw [Finset.sum_range_succ, aux_mainBumpOneLongTwo_sum_range_two_mul]
  rw [Finset.sum_range_succ]
  ac_rfl
end Auto
