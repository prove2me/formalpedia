-- Prove2me | solution 1 for LiCriterion.norm_sq_lt_norm_sq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T09:25:39.388559+00:00
-- url     : https://prove2.me/submissions/a6e7e17e-aa48-49d6-99a7-cfcfdb0a6c37

import Mathlib.Analysis.Complex.Basic
import Definitions.hex_3c.hex_76.Def_Lc_LiCriterion_MobiusMap

set_option autoImplicit false
open LiCriterion
open Complex Real
namespace LiCriterion
theorem _root_.solution {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : a < b ↔ a ^ 2 < b ^ 2 := by
  constructor
  · intro hlt
    have h_neg : -b < a := by
      rw [neg_lt]
      have hb_pos : 0 < b := lt_of_le_of_lt ha hlt
      linarith
    exact sq_lt_sq' h_neg hlt
  · intro hsq
    have ha_eq : a = √(a ^ 2) := (Real.sqrt_sq ha).symm
    have hb_eq : b = √(b ^ 2) := (Real.sqrt_sq hb).symm
    rw [ha_eq, hb_eq]
    exact Real.sqrt_lt_sqrt (sq_nonneg a) hsq
end LiCriterion
