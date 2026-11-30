-- Prove2me | solution 2 for Auto.aux_caseOne_min_one_subadd
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:11:23.968431+00:00
-- url     : https://prove2.me/submissions/02faf9d4-4a2f-48a0-97c8-740aa93af920

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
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
