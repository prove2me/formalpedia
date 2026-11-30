-- Prove2me | solution 1 for N4Code.reduce_to_linear_or_class1
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T06:58:09.989635+00:00
-- url     : https://prove2.me/submissions/ac09e10b-a2eb-49ec-9cf9-ae1724e7c11a

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Theorems.hex_ec.hex_c2.Thm_N4Code_universalBetter_of_equal_right
import Theorems.hex_3d.hex_4c.Thm_N4Code_only_types_13456
import Theorems.hex_39.hex_7b.Thm_N4Code_descent_to_linear_or_class1
import Theorems.hex_1d.hex_e2.Thm_N4Code_remove_type0
import Theorems.hex_1d.hex_9c.Thm_N4Code_eliminate_type7
import Theorems.hex_cd.hex_54.Thm_N4Code_degenerate_to_linear
import Theorems.hex_72.hex_92.Thm_N4Code_Columns07_normalize
import Theorems.hex_19.hex_7a.Thm_N4Code_Equivalent_normalize
import Theorems.hex_e2.hex_77.Thm_N4Code_even_pair
import Theorems.hex_87.hex_40.Thm_N4Code_universalBetter_trans
import Theorems.hex_c4.hex_b8.Thm_N4Code_universalEqual_of_equivalent


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators
namespace N4Code
theorem _root_.solution {n : ℕ} (hn : 2 ≤ n) (C : Code n) :
    ∃ C' : Code n, (IsLinear C' ∨ ClassI C') ∧ UniversalBetter C' C := by
  rcases even_pair C with ⟨i, j, hij, heven⟩
  let C1 : Code n := normalizeCode C i j
  have hEq1 : UniversalEqual C1 C := universalEqual_of_equivalent C C1 (Equivalent_normalize C i j)
  have h07 : Columns07 C1 := Columns07_normalize C i j hij
  rcases remove_type0 C1 h07 with ⟨C2, hb2, h07_2, h0_2⟩
  have hb2C : UniversalBetter C2 C := universalBetter_of_equal_right C2 C1 C hb2 hEq1
  rcases eliminate_type7 C2 h07_2 h0_2 with ⟨C3, hb3, htot3⟩
  have hb3C : UniversalBetter C3 C := universalBetter_trans hb3 hb2C
  rcases only_types_13456 C3 htot3 with ⟨C4, hb4, htot4⟩
  have hb4C : UniversalBetter C4 C := universalBetter_trans hb4 hb3C
  by_cases hlin : IsLinear C4
  · exact ⟨C4, Or.inl hlin, hb4C⟩
  · by_cases hci : ClassI C4
    · exact ⟨C4, Or.inr hci, hb4C⟩
    · by_cases h1pos : 0 < count C4 1
      · rcases descent_to_linear_or_class1 C4 hci h1pos htot4 with ⟨C5, hlc, hb5, hlt⟩
        exact ⟨C5, hlc, universalBetter_trans hb5 hb4C⟩
      · have h1z : count C4 1 = 0 := by omega
        rcases degenerate_to_linear C4 hn htot4 h1z hlin with ⟨C5, hlin5, hb5⟩
        exact ⟨C5, Or.inl hlin5, universalBetter_trans hb5 hb4C⟩
end N4Code
