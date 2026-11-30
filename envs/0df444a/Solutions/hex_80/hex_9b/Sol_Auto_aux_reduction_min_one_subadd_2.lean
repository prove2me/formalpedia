-- Prove2me | solution 2 for Auto.aux_reduction_min_one_subadd
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:39:15.866119+00:00
-- url     : https://prove2.me/submissions/d0940eea-a181-46aa-87ac-63ed28b7221a

module
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution (a b : ℝ) (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) :
    min 1 (a + b) ≤ min 1 a + min 1 b := by
  by_cases ha : 1 ≤ a
  · calc
      min 1 (a + b) ≤ 1 := min_le_left _ _
      _ ≤ min 1 a + min 1 b := by
        rw [min_eq_left ha]
        linarith [le_min (by norm_num : (0 : ℝ) ≤ 1) hb0]
  by_cases hb : 1 ≤ b
  · calc
      min 1 (a + b) ≤ 1 := min_le_left _ _
      _ ≤ min 1 a + min 1 b := by
        rw [min_eq_left hb]
        linarith [le_min (by norm_num : (0 : ℝ) ≤ 1) ha0]
  · have ha' : a ≤ 1 := le_of_not_ge ha
    have hb' : b ≤ 1 := le_of_not_ge hb
    rw [min_eq_right ha', min_eq_right hb']
    exact min_le_right _ _
end Auto
