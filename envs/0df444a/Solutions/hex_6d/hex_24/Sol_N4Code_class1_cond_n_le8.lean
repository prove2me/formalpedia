-- Prove2me | solution 1 for N4Code.class1_cond_n_le8
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T07:21:48.392094+00:00
-- url     : https://prove2.me/submissions/5efba44f-ab80-4e6a-a178-e81f2a8b8462

import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Definitions.hex_ef.hex_c1.Def_N4Code_Performance
import Definitions.hex_f1.hex_cc.Def_N4Code_Nbig
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Definitions.hex_9a.hex_fb.Def_N4Code_FiniteN
import Theorems.hex_36.hex_23.Thm_N4Code_class1_min


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n : ℕ} (hn8 : n ≤ 8) (C : Code n)
    (h : ClassI C) (h1 : 3 ≤ count C 1) (t : Fin n) (ht : C t = col1) :
    UniversalBetter (replaceColumn C t (argminType C)) C := by
  have htot : totalCounts C {1, 3, 5, 6} = n := h.2.2
  have hmin : min (count C 3) (min (count C 5) (count C 6)) ≤ 1 := by
    by_contra hnot
    have h2 : 2 ≤ min (count C 3) (min (count C 5) (count C 6)) := by omega
    have h3 : 2 ≤ count C 3 := le_trans h2 (min_le_left _ _)
    have h5 : 2 ≤ count C 5 := le_trans (le_trans h2 (min_le_right _ _)) (min_le_left _ _)
    have h6 : 2 ≤ count C 6 := le_trans (le_trans h2 (min_le_right _ _)) (min_le_right _ _)
    have hsum : count C 1 + count C 3 + count C 5 + count C 6 = n := by
      calc
        count C 1 + count C 3 + count C 5 + count C 6
            = ∑ i ∈ ({1, 3, 5, 6} : Finset ℕ), count C i := by
              simp [Finset.sum_insert]
              omega
        _ = n := htot
    have hle : count C 3 + count C 5 + count C 6 ≤ 5 := by omega
    have hge : 6 ≤ count C 3 + count C 5 + count C 6 := by omega
    omega
  exact class1_min C t h ht hmin
end N4Code
