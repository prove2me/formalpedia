-- Prove2me | solution 1 for N4Code.n3_classify_class1
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:10:51.102309+00:00
-- url     : https://prove2.me/submissions/a1f74150-266c-4916-85a9-b903eac9f61e

import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Definitions.hex_ef.hex_c1.Def_N4Code_Performance
import Definitions.hex_f1.hex_cc.Def_N4Code_Nbig
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Definitions.hex_9a.hex_fb.Def_N4Code_FiniteN
import Theorems.hex_17.hex_83.Thm_N4Code_n3_strict_133
import Theorems.hex_2e.hex_c1.Thm_N4Code_n3_strict_155
import Theorems.hex_c5.hex_c3.Thm_N4Code_n3_strict_166
import Theorems.hex_bd.hex_07.Thm_N4Code_n3_strict_111
import Theorems.hex_f5.hex_65.Thm_N4Code_n3_class1_equiv_133
import Theorems.hex_6f.hex_48.Thm_N4Code_n3_class1_equiv_155
import Theorems.hex_1e.hex_b6.Thm_N4Code_n3_class1_equiv_166
import Theorems.hex_9b.hex_19.Thm_N4Code_n3_class1_equiv_111
import Theorems.hex_c4.hex_b8.Thm_N4Code_universalEqual_of_equivalent
import Theorems.hex_4d.hex_2b.Thm_N4Code_universalStrictBetter_of_eq_left


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution (C : Code 3) (h : ClassI C) : StrictBetter3 C := by
  have hodd1 : Odd (count C 1) := h.1
  have hpar := h.2.1
  have htot := h.2.2
  have hsum : count C 1 + count C 3 + count C 5 + count C 6 = 3 := by
    unfold totalCounts at htot
    simp [Finset.sum_insert] at htot
    omega
  rcases hodd1 with ⟨a, ha⟩
  have h1cases : count C 1 = 1 ∨ count C 1 = 3 := by omega
  rcases h1cases with h1 | h1
  · rcases hpar with hE | hO
    · rcases hE with ⟨h3e, h5e, h6e⟩
      have hcases : count C 3 = 2 ∨ count C 5 = 2 ∨ count C 6 = 2 := by
        rcases h3e with ⟨a, ha3⟩
        rcases h5e with ⟨b, hb5⟩
        rcases h6e with ⟨c, hc6⟩
        omega
      rcases hcases with h3 | h5 | h6
      · have heq := n3_class1_equiv_133 C h h1 h3
        exact ⟨linearCode 1 2 0, universalStrictBetter_of_eq_left n3_strict_133
          (universalEqual_of_equivalent C code133 heq)⟩
      · have heq := n3_class1_equiv_155 C h h1 h5
        exact ⟨linearCode 1 2 0, universalStrictBetter_of_eq_left n3_strict_155
          (universalEqual_of_equivalent C code155 heq)⟩
      · have heq := n3_class1_equiv_166 C h h1 h6
        exact ⟨linearCode 1 2 0, universalStrictBetter_of_eq_left n3_strict_166
          (universalEqual_of_equivalent C code166 heq)⟩
    · rcases hO with ⟨h3o, h5o, h6o⟩
      rcases h3o with ⟨a, ha3⟩
      rcases h5o with ⟨b, hb5⟩
      rcases h6o with ⟨c, hc6⟩
      omega
  · have heq := n3_class1_equiv_111 C h h1
    exact ⟨code113, universalStrictBetter_of_eq_left n3_strict_111
      (universalEqual_of_equivalent C code111 heq)⟩
end N4Code
