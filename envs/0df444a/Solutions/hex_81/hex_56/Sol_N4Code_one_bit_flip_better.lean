-- Prove2me | solution 1 for N4Code.one_bit_flip_better
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:26:13.590701+00:00
-- url     : https://prove2.me/submissions/be22e655-64be-4674-9c75-caf5c1b4a83f

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Theorems.hex_ff.hex_cc.Thm_N4Code_Y5_empty_of_even_w23
import Theorems.hex_13.hex_c5.Thm_N4Code_cumulative_no_y5


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators
namespace N4Code
theorem _root_.solution {n : ℕ} (C C' : Code n) (t : Fin n)
    (hcol : C t = col1) (hcol' : C' t = col3)
    (hsame : ∀ u : Fin n, u ≠ t → C' u = C u)
    (heven : Even (hammingDist (row2 C) (row3 C))) :
    UniversalBetter C' C := by
  exact (cumulative_no_y5 C C' t hcol hcol' hsame
    (Y5_empty_of_even_w23 C t hcol heven)).1
end N4Code
