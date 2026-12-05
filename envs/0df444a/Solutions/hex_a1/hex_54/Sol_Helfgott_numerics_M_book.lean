-- Prove2me | solution 1 for Helfgott.numerics_M_book
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-05T09:01:03.839891+00:00
-- url     : https://prove2.me/submissions/49dfb8fa-caa0-4dd3-8dd4-ee50c09ce160
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_5e.hex_29.Thm_Helfgott_numerics_cell0_book
import Theorems.hex_ec.hex_24.Thm_Helfgott_numerics_cell1_book
import Theorems.hex_11.hex_0f.Thm_Helfgott_numerics_cell2_book
import Theorems.hex_d4.hex_dc.Thm_Helfgott_numerics_cell3_book
import Theorems.hex_04.hex_f3.Thm_Helfgott_numerics_cell4_book
import Theorems.hex_cf.hex_74.Thm_Helfgott_numerics_cell5_book
import Theorems.hex_79.hex_b9.Thm_Helfgott_numerics_cell6_book
import Theorems.hex_8d.hex_6e.Thm_Helfgott_numerics_cell7_book
import Theorems.hex_34.hex_7d.Thm_Helfgott_numerics_cell8_book
import Theorems.hex_b3.hex_54.Thm_Helfgott_numerics_asymp_goal_book_corrected
import Definitions.hex_08.hex_1b.Def_Helfgott_NumericsCore
import Mathlib.Tactic

/-
Reduction of `Helfgott.numerics_M_book` to the finite cell decomposition of the external
`numerics_M` (calr3/ternary-goldbach, NumericsFinal.lean). The ten imported statements are
the nine finite cells `NumericsCells.lean: cell0..cell8` and the asymptotic cell
`NumericsAsymp.lean: asymp_goal`; they partition the range x >= 4.9e26 and each concludes
`NumericsGoal x`. All ten are registered as prerequisites of this node.

The finite cells cover [4.9e26, 4.9e101] and asymp_goal covers x >= 4.9e101. The dispatch
below selects the cell containing x; each branch is a direct application of the
corresponding cell statement.
-/

theorem solution (x : ℝ) (hx : (49 : ℝ)*10^25 ≤ x) :
    Helfgott.NumericsGoal x := by
  by_cases h0 : x ≤ (1470000000000000000000000000 : ℝ)
  · exact Helfgott.numerics_cell0_book x (by norm_num at hx ⊢; linarith) h0
  by_cases h1 : x ≤ (4900000000000000000000000000 : ℝ)
  · exact Helfgott.numerics_cell1_book x (by linarith) h1
  by_cases h2 : x ≤ (49000000000000000000000000000 : ℝ)
  · exact Helfgott.numerics_cell2_book x (by linarith) h2
  by_cases h3 : x ≤ (490000000000000000000000000000 : ℝ)
  · exact Helfgott.numerics_cell3_book x (by linarith) h3
  by_cases h4 : x ≤ (49000000000000000000000000000000 : ℝ)
  · exact Helfgott.numerics_cell4_book x (by linarith) h4
  by_cases h5 : x ≤ (490000000000000000000000000000000000 : ℝ)
  · exact Helfgott.numerics_cell5_book x (by linarith) h5
  by_cases h6 : x ≤ (49000000000000000000000000000000000000000000 : ℝ)
  · exact Helfgott.numerics_cell6_book x (by linarith) h6
  by_cases h7 : x ≤ (490000000000000000000000000000000000000000000000000000000000 : ℝ)
  · exact Helfgott.numerics_cell7_book x (by linarith) h7
  by_cases h8 : x ≤ (490000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ)
  · exact Helfgott.numerics_cell8_book x (by linarith) h8
  · exact Helfgott.numerics_asymp_goal_book_corrected x (by
      -- h8: cell8 上界 < x；cell8 上界 = 4.9e101 = 49*10^100
      norm_num at h8 ⊢
      linarith)
