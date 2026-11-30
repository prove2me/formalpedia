-- Prove2me | solution 1 for RamanujanNested.oscillatory_alpha_tenth_admissible
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:01:50.970796+00:00
-- url     : https://prove2.me/submissions/51861326-5cca-405e-96b4-3fbb1d839c60

module
public import Definitions.hex_8c.hex_dc.Def_RamanujanNested_ControlledNegative
public import Definitions.hex_a7.hex_ad.Def_RamanujanNested_Convergence
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Definitions.hex_14.hex_cc.Def_RamanujanNested_Oscillatory
public import Theorems.hex_19.hex_df.Thm_RamanujanNested_one_le_rStar


set_option autoImplicit true
@[expose] public section
open RamanujanNested
namespace RamanujanNested
theorem _root_.solution :
    (1 : ℝ) / 10 ≤ 1 / rStar (1 + 1 / 10) := by
  have hA : (0 : ℝ) ≤ 1 + 1 / 10 := by norm_num
  have hrpos : (0 : ℝ) < rStar (1 + 1 / 10) := lt_of_lt_of_le one_pos (one_le_rStar hA)
  have hle2 : rStar (1 + 1 / 10) ≤ 2 := by
    unfold rStar
    have hY : (0 : ℝ) ≤ 4 - (1 + (1 : ℝ) / 10) := by norm_num
    have hXY : (1 + (1 : ℝ) / 10) ^ 2 + 4 ≤ (4 - (1 + (1 : ℝ) / 10)) ^ 2 := by norm_num
    have hs : Real.sqrt ((1 + (1 : ℝ) / 10) ^ 2 + 4) ≤ 4 - (1 + (1 : ℝ) / 10) := by
      calc Real.sqrt ((1 + (1 : ℝ) / 10) ^ 2 + 4)
          ≤ Real.sqrt ((4 - (1 + (1 : ℝ) / 10)) ^ 2) := Real.sqrt_le_sqrt hXY
        _ = 4 - (1 + (1 : ℝ) / 10) := Real.sqrt_sq hY
    linarith
  have hstep : (1 : ℝ) / 2 ≤ 1 / rStar (1 + 1 / 10) :=
    one_div_le_one_div_of_le hrpos hle2
  linarith
end RamanujanNested
