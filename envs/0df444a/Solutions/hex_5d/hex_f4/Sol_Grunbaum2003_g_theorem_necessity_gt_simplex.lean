-- Prove2me | solution 1 for Grunbaum2003.g_theorem_necessity_gt_simplex
-- status  : ACCEPTED   (prove)
-- author  : @kmehltretter82
-- created : 2026-11-09T02:01:05.843945+00:00
-- url     : https://prove2.me/submissions/e7b4c43d-1bbe-4330-905e-36675248797e

import Definitions.hex_d7.hex_ec.Def_Grunbaum2003_IsSimplicialDPolytope
import Definitions.hex_10.hex_c2.Def_Grunbaum2003_faceCount
import Definitions.hex_2e.hex_dd.Def_Grunbaum2003_IsMSequence
import Definitions.hex_36.hex_45.Def_Grunbaum2003_gTheoremMatrix
import Theorems.hex_95.hex_a0.Thm_Grunbaum2003_g_theorem_necessity_stacked_and_simplicial_facets
import Theorems.hex_35.hex_15.Thm_Grunbaum2003_g_theorem_necessity_nonstacked
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Order.Interval.Finset.Nat

set_option autoImplicit false
open scoped BigOperators Classical

open Grunbaum2003

theorem solution (d : ℕ) (hd : 4 ≤ d) (P : Set (Fin d → ℝ))
    (hP : IsSimplicialDPolytope P) (hV_gt : d + 1 < faceCount P 0) :
    ∃ g : ℕ → ℕ, IsMSequence (d / 2) g ∧
      ∀ j : Fin d, (faceCount P j.val : ℤ) =
        ∑ i ∈ Finset.range (d / 2 + 1), (g i : ℤ) * gTheoremMatrix d i j.succ.val := by
  by_cases hStacked : ∀ j : Fin d, (faceCount P j.val : ℤ) =
      (Nat.choose (d + 1) j.succ.val : ℤ) +
        ((faceCount P 0 - (d + 1) : ℕ) : ℤ) * gTheoremMatrix d 1 j.succ.val
  · obtain ⟨g, hg, _, _, hF⟩ :=
      Grunbaum2003.g_theorem_necessity_stacked_and_simplicial_facets.2 d hd P hP hV_gt hStacked
    exact ⟨g, hg, hF⟩
  · exact Grunbaum2003.g_theorem_necessity_nonstacked d hd P hP hV_gt hStacked
