-- Prove2me | solution 1 for LiCriterion.core_eq_neg_sq_div
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T09:59:15.693025+00:00
-- url     : https://prove2.me/submissions/dc09e91d-0acb-4604-aa82-7d071e4653c2

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Complex.Basic
import Definitions.hex_0d.hex_85.Def_Lc_LiCriterion_GenusOne
import Theorems.hex_b1.hex_be.Thm_LiCriterion_two_sub_add_inv_eq_neg_sq_div

set_option autoImplicit false
open scoped BigOperators
open LiCriterion
noncomputable section
namespace LiCriterion
theorem _root_.solution (m : ℕ) (w : ℂ) (hw : w ≠ 0) :
    core m w = -((w ^ m - 1) ^ 2) / (w ^ m) := by
  have ht : w ^ m ≠ 0 := pow_ne_zero m hw
  simpa [core] using (two_sub_add_inv_eq_neg_sq_div (t := w ^ m) ht)
end LiCriterion
