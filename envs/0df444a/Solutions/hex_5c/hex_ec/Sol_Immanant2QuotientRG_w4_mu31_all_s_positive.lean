-- Prove2me | solution 1 for Immanant2QuotientRG.w4_mu31_all_s_positive
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T16:16:19.695865+00:00
-- url     : https://prove2.me/submissions/cb4055f2-f418-4ee5-9f8a-ad19d445927d

import Definitions.hex_b4.hex_59.Def_Immanant2QuotientRG_92ZVHX
import Theorems.hex_c7.hex_a9.Thm_Immanant2QuotientRG_evalPoly_pos_of_pos_head
import Theorems.hex_c5.hex_b0.Thm_Immanant2QuotientRG_evalPoly_shift

open Immanant2QuotientRG

theorem solution (t : Nat) :
    0 < evalPoly i4_31_even (3 + (t : Int)) ∧
    0 < evalPoly i4_31_odd (3 + (t : Int)) := by
  have h1 : polyShift i4_31_even 3 = [72, 151, 35, 2] := by decide
  have h2 : polyShift i4_31_odd 3 = [66, 155, 35, 2] := by decide
  rw [← evalPoly_shift, h1, ← evalPoly_shift, h2]
  exact ⟨evalPoly_pos_of_pos_head 72 [151, 35, 2] (by decide) (by decide) t,
         evalPoly_pos_of_pos_head 66 [155, 35, 2] (by decide) (by decide) t⟩
