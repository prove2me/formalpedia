-- Prove2me | solution 1 for BN.row3_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:29:48.273835+00:00
-- url     : https://prove2.me/submissions/2f0530a3-4187-4245-b5b8-8894deb7af37

import Definitions.hex_d9.hex_3a.Def_BN_TN_Basic
import Mathlib.Analysis.Convex.Slope
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Definitions.hex_dc.hex_be.Def_BN_TN_Convex
import Theorems.hex_fe.hex_48.Thm_BN_row3_zero
import Theorems.hex_7e.hex_4f.Thm_BN_row3_one
import Theorems.hex_d4.hex_d7.Thm_BN_row3_two
attribute [local simp] BN.row3_zero
attribute [local simp] BN.row3_one
attribute [local simp] BN.row3_two

set_option autoImplicit true
open Function Matrix Set
open BN
variable {f : ℝ → ℝ}
namespace BN
theorem _root_.solution (hfnn : ∀ x, 0 ≤ x → 0 ≤ f x) {t : ℝ} (ht : 0 < t) (j : Fin 3) :
    0 ≤ row3 f t j := by
  fin_cases j
  · simp
  · exact ht.le
  · exact hfnn t ht.le
end BN
