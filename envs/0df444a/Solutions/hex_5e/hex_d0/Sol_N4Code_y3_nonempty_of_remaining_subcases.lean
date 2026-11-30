-- Prove2me | solution 1 for N4Code.y3_nonempty_of_remaining_subcases
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:26:40.496889+00:00
-- url     : https://prove2.me/submissions/a9056705-ceb7-4a23-9a1f-0bcfe6b6bbdf

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Theorems.hex_5d.hex_e5.Thm_N4Code_y3_nonempty_of_table
import Theorems.hex_d2.hex_0b.Thm_N4Code_count_pos_of_colVal


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n) (t : Fin n)
    (hcol : C t = col1) (h07 : Columns07 C)
    (h2e : Even (count C 2)) (h3o : Odd (count C 3))
    (h6o : Odd (count C 6)) (h7e : Even (count C 7))
    (hsub : (0 < count C 2) ∨ (0 < count C 7) ∨
      (0 < count C 4 + count C 5) ∨ (3 ≤ count C 1)) :
    ∃ y : Word n, Y3 C t y := by
  have hc1 : 1 ≤ count C 1 := count_pos_of_colVal C t (by rw [hcol]; decide)
  rcases h2e with ⟨p2, hp2⟩
  rcases h3o with ⟨p3, hp3⟩
  rcases h6o with ⟨p6, hp6⟩
  rcases h7e with ⟨p7, hp7⟩
  rcases hsub with h2pos | h7pos | h45pos | h1ge3
  · -- case 8-1: |2| > 0
    refine y3_nonempty_of_table C t hcol h07 1 (p2 + 1) p3 0 0 p6 p7 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · rw [hp2, hp3, hp6, hp7]
      omega
    · omega
    · omega
  · -- case 8-2: |7| > 0
    refine y3_nonempty_of_table C t hcol h07 1 p2 (p3 + 1) 0 0 (p6 + 1) (p7 - 1) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · rw [hp2, hp3, hp6, hp7]
      omega
    · omega
    · omega
  · -- case 8-3: |4| + |5| > 0
    refine y3_nonempty_of_table C t hcol h07 1 p2 p3 0 0 (p6 + 1) p7 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · rw [hp2, hp3, hp6, hp7]
      omega
    · omega
    · omega
  · -- case 8-4: |1| ≥ 3
    refine y3_nonempty_of_table C t hcol h07 1 p2 (p3 + 1) 0 0 p6 p7 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · rw [hp2, hp3, hp6, hp7]
      omega
    · omega
    · omega
end N4Code
