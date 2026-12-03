-- Prove2me | solution 1 for QuadStatRE.Main.lemma_4_2
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:02:56.55306+00:00
-- url     : https://prove2.me/submissions/fdf899aa-f879-42dd-8b72-e6924f4d8305

import Mathlib
import Definitions.hex_d9.hex_6d.Def_QuadStatRE_Main_RMSharing

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

open QuadraticRE QuadStatRE.Main

theorem solution (a b c : F2) (α β γ : Fin 4 → F2) :
    ∑ k : Fin 15, rmShare a α k * rmShare b β k * rmShare c γ k = a * b * c := by
  simp only [rmShare, dotProduct, Fin.sum_univ_four]
  norm_num [Fin.sum_univ_succ, uvec, Nat.testBit_eq_decide_div_mod_eq]
  have h2 : (2 : F2) = 0 := by decide
  have h4 : (4 : F2) = 0 := by decide
  have h8 : (8 : F2) = 0 := by decide
  have h15 : (15 : F2) = 1 := by decide
  ring_nf
  simp only [h2, h4, h8, h15, mul_zero, mul_one, add_zero, zero_add]
