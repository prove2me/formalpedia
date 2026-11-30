-- Prove2me | solution 1 for BN.CP.Pair.isCompletelyPositive_vecMulVec_add_smul_sub_single
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T06:08:06.014207+00:00
-- url     : https://prove2.me/submissions/daf0779f-308c-4208-ac32-adc9bc6047de

import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
import Definitions.hex_1d.hex_37.Def_BN_Basic_Inner
import Mathlib.Data.Finset.Prod
import Definitions.hex_c3.hex_02.Def_BN_CP_Pair
import Theorems.hex_a2.hex_87.Thm_BN_CP_Pair_pairLeft_nonneg
import Theorems.hex_d0.hex_b1.Thm_BN_CP_Pair_pairRight_nonneg
import Theorems.hex_ed.hex_27.Thm_BN_CP_Pair_rankOne_pair_identity
import Theorems.hex_29.hex_e4.Thm_BN_CP_Pair_interpolate_pair
import Theorems.hex_14.hex_a0.Thm_BN_IsCompletelyPositive_add
import Theorems.hex_2a.hex_10.Thm_BN_IsCompletelyPositive_smul
import Theorems.hex_06.hex_0a.Thm_BN_isCompletelyPositive_vecMulVec
import Theorems.hex_41.hex_6d.Thm_BN_posPart_apply
attribute [local simp] BN.posPart_apply



set_option autoImplicit true
open Matrix
open BN
variable {n : Type*} [Fintype n] [DecidableEq n]
set_option linter.unusedSectionVars false
namespace BN
theorem _root_.solution {p : n → ℝ} (hp : 0 ≤ p)
    {i j : n} (hij : i ≠ j) {h : ℝ} (h0 : 0 ≤ h) (hle : h ≤ p i * p j) :
    IsCompletelyPositive
      (vecMulVec p p + h • vecMulVec (e i - e j) (e i - e j)) := by
  set a := p i
  set b := p j
  by_cases hab0 : a * b = 0
  · have hh : h = 0 := le_antisymm (hle.trans_eq hab0) h0
    simpa [hh] using isCompletelyPositive_vecMulVec hp
  · have habpos : 0 < a * b :=
      lt_of_le_of_ne (mul_nonneg (hp i) (hp j)) (Ne.symm hab0)
    have ha : 0 < a := pos_of_mul_pos_left habpos (hp j)
    have hb : 0 < b := pos_of_mul_pos_right habpos (hp i)
    have habs : 0 < a + b := add_pos ha hb
    set t := h / (a * b)
    have ht0 : 0 ≤ t := div_nonneg h0 habpos.le
    have ht1 : t ≤ 1 := (div_le_one habpos).mpr hle
    have hth : t * (a * b) = h := div_mul_cancel₀ h hab0
    have hCP :
        IsCompletelyPositive
          (vecMulVec p p + (a * b) • vecMulVec (e i - e j) (e i - e j)) := by
      rw [rankOne_pair_identity hij habs]
      refine ((isCompletelyPositive_vecMulVec (pairLeft_nonneg hp i j)).smul ?_).add
        ((isCompletelyPositive_vecMulVec (pairRight_nonneg hp i j)).smul ?_)
      · exact div_nonneg ha.le habs.le
      · exact div_nonneg hb.le habs.le
    have hleft : IsCompletelyPositive ((1 - t) • vecMulVec p p) :=
      (isCompletelyPositive_vecMulVec hp).smul (sub_nonneg.mpr ht1)
    have := hleft.add (hCP.smul ht0)
    convert this using 1
    exact (interpolate_pair (p := p) (i := i) (j := j) (h := h) (t := t) hth).symm
end BN
