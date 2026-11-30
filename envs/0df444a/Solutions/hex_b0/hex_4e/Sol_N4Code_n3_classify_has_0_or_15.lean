-- Prove2me | solution 1 for N4Code.n3_classify_has_0_or_15
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:09:42.866645+00:00
-- url     : https://prove2.me/submissions/dd2b9d1a-d38c-421a-80ef-3001ef05c965

import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Definitions.hex_ef.hex_c1.Def_N4Code_Performance
import Definitions.hex_f1.hex_cc.Def_N4Code_Nbig
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Definitions.hex_9a.hex_fb.Def_N4Code_FiniteN
import Theorems.hex_a7.hex_4b.Thm_N4Code_equivalent_replace_flip
import Theorems.hex_0c.hex_01.Thm_N4Code_inSet3_of_equiv
import Theorems.hex_44.hex_fb.Thm_N4Code_strictBetter3_of_equiv
import Theorems.hex_06.hex_d3.Thm_N4Code_n3_classify_col0

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution (C : Code 3)
    (h : ∃ t : Fin 3, C t = col0 ∨ C t = col15) :
    InSet3 C ∨ StrictBetter3 C := by
  rcases h with ⟨t, ht⟩
  rcases ht with ht0 | ht15
  · exact n3_classify_col0 C t ht0
  · let Ct : Code 3 := replaceColumn C t col0
    have hflip : Ct t = col0 := by simp [Ct, replaceColumn]
    have hfc : flipCol (C t) = col0 := by rw [ht15]; decide
    have h1 : Equivalent C (replaceColumn C t (flipCol (C t))) := equivalent_replace_flip C t
    have hcodes : replaceColumn C t (flipCol (C t)) = Ct := by
      ext u
      by_cases hu : u = t <;> simp [Ct, replaceColumn, hu, hfc]
    have hEq : Equivalent C Ct := by
      rw [hcodes] at h1
      exact h1
    rcases n3_classify_col0 Ct t hflip with hIn | hStrict
    · exact Or.inl (inSet3_of_equiv hEq hIn)
    · exact Or.inr (strictBetter3_of_equiv hEq hStrict)
end N4Code
