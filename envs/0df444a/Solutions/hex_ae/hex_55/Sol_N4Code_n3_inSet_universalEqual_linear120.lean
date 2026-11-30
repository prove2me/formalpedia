-- Prove2me | solution 1 for N4Code.n3_inSet_universalEqual_linear120
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:12:48.324594+00:00
-- url     : https://prove2.me/submissions/a990de69-a7d2-42ec-b7da-8740ebc48bc7

import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Definitions.hex_ef.hex_c1.Def_N4Code_Performance
import Definitions.hex_f1.hex_cc.Def_N4Code_Nbig
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Definitions.hex_9a.hex_fb.Def_N4Code_FiniteN
import Theorems.hex_db.hex_7a.Thm_N4Code_n3_code135_eq_linear120
import Theorems.hex_66.hex_ab.Thm_N4Code_n3_code136_eq_linear120
import Theorems.hex_07.hex_bc.Thm_N4Code_n3_CA_eq_linear120
import Theorems.hex_d8.hex_06.Thm_N4Code_n3_linear111_eq_linear120
import Theorems.hex_9b.hex_c6.Thm_N4Code_universalEqual_of_eq
import Theorems.hex_c4.hex_b8.Thm_N4Code_universalEqual_of_equivalent
import Theorems.hex_4f.hex_bd.Thm_N4Code_universalEqual_symm
import Theorems.hex_19.hex_a2.Thm_N4Code_universalEqual_trans


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {C : Code 3} (h : InSet3 C) :
    UniversalEqual C (linearCode 1 2 0) := by
  rcases h with ⟨C', hEq, hIn⟩
  have hC' : UniversalEqual C' (linearCode 1 2 0) := by
    simp [InOptimal3] at hIn
    rcases hIn with h135 | h136 | hCA | h111 | h120
    · exact universalEqual_trans (universalEqual_of_eq h135) n3_code135_eq_linear120
    · exact universalEqual_trans (universalEqual_of_eq h136) n3_code136_eq_linear120
    · exact universalEqual_trans (universalEqual_of_eq hCA) n3_CA_eq_linear120
    · exact universalEqual_trans (universalEqual_of_eq h111) n3_linear111_eq_linear120
    · exact universalEqual_of_eq h120
  exact universalEqual_trans (universalEqual_symm (universalEqual_of_equivalent C C' hEq)) hC'
end N4Code
