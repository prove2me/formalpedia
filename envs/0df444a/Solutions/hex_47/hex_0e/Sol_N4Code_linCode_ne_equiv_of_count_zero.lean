-- Prove2me | solution 1 for N4Code.linCode_ne_equiv_of_count_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T10:14:58.023051+00:00
-- url     : https://prove2.me/submissions/f9f22372-135d-4905-b4a8-40e9e65f373a

import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Definitions.hex_f1.hex_cc.Def_N4Code_Nbig
import Theorems.hex_70.hex_f3.Thm_N4Code_linCode_equiv_sorted

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n a b c A B C : ℕ}
    (hsum1 : a + b + c = n) (hsum2 : A + B + C = n)
    (hzero : b = 0 ∨ c = 0) (hpos : 0 < A ∧ 0 < B ∧ 0 < C) :
    ¬ Equivalent (linCode a b c hsum1) (linCode A B C hsum2) := by
  intro h
  have hs := linCode_equiv_sorted hsum1 hsum2 h
  have hmin1 : min a (min b c) = 0 := by
    rcases hzero with hb | hc
    · rw [hb]; simp
    · rw [hc]; simp
  have hmin2 : 1 ≤ min A (min B C) := by omega
  rw [hs.2.1] at hmin1
  omega
end N4Code
