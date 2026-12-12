-- Prove2me | solution 1 for Immanant2QuotientRG.w3_mu21_all_s_negative
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T16:15:29.087961+00:00
-- url     : https://prove2.me/submissions/755ec530-c967-4bd9-8c7e-6678ec4b34b3

import Definitions.hex_b4.hex_59.Def_Immanant2QuotientRG_92ZVHX
import Theorems.hex_c7.hex_a9.Thm_Immanant2QuotientRG_evalPoly_pos_of_pos_head

open Immanant2QuotientRG

theorem solution (t : Nat) :
    let s : Int := (t : Int) + 1
    0 < 2 * s - 1 ∧ 0 < 2 * s + 3 ∧
    0 < s * s + s + 6 ∧ 0 < s * s + s + 2 ∧
    0 < s * s + s + 8 ∧ 0 < s * s + s + 4 ∧
    0 < evalPoly w3_21_even_core s ∧
    0 < evalPoly w3_21_odd_core s := by
  dsimp only
  have hs0 : 0 ≤ (t : Int) + 1 := by omega
  have hsq : 0 ≤ ((t : Int) + 1) * ((t : Int) + 1) := Int.mul_nonneg hs0 hs0
  have hev : 0 < evalPoly w3_21_even_core ((t + 1 : Nat) : Int) :=
    evalPoly_pos_of_pos_head 36 [48, 142, 189, 97, 3, 1] (by decide) (by decide) (t + 1)
  have hodd : 0 < evalPoly w3_21_odd_core ((t + 1 : Nat) : Int) :=
    evalPoly_pos_of_pos_head 196 [148, 248, 201, 103, 3, 1] (by decide) (by decide) (t + 1)
  have hcast : ((t + 1 : Nat) : Int) = (t : Int) + 1 := Int.natCast_succ t
  rw [hcast] at hev hodd
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, hev, hodd⟩
