-- Prove2me | solution 1 for N4Code.class2_of_w24_even_odd_w03_w13
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:31:37.736775+00:00
-- url     : https://prove2.me/submissions/f87393ec-40cd-4af7-816d-2f7287ebfb71

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Theorems.hex_74.hex_3e.Thm_N4Code_types_1356_of_totalCounts
import Theorems.hex_00.hex_11.Thm_N4Code_hammingDist_row2_row3_of_types1356
import Theorems.hex_47.hex_a1.Thm_N4Code_hammingDist_row0_row2_of_types1356
import Theorems.hex_d2.hex_99.Thm_N4Code_hammingDist_row1_row2_of_types1356
import Theorems.hex_df.hex_ce.Thm_N4Code_class2_parity_of_weights

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n)
    (htot : totalCounts C {1,3,5,6} = n) (h1pos : 0 < count C 1)
    (h03 : Odd (hammingDist (row0 C) (row2 C)))
    (h13 : Odd (hammingDist (row1 C) (row2 C)))
    (h24 : Even (hammingDist (row2 C) (row3 C))) :
    ClassII C := by
  have htypes := types_1356_of_totalCounts C htot
  rw [hammingDist_row0_row2_of_types1356 C htypes] at h03
  rw [hammingDist_row1_row2_of_types1356 C htypes] at h13
  rw [hammingDist_row2_row3_of_types1356 C htypes] at h24
  have hpar := class2_parity_of_weights (count C 1) (count C 3) (count C 5) (count C 6) h03 h13 h24
  constructor
  · exact h1pos
  · constructor
    · exact htot
    · rcases hpar.2 with h2a | h2b
      · exact Or.inl ⟨hpar.1, h2a.1, h2a.2.1, h2a.2.2⟩
      · exact Or.inr ⟨hpar.1, h2b.1, h2b.2.1, h2b.2.2⟩
end N4Code
