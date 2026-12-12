-- Prove2me | solution 1 for Immanant2QuotientRG.odd_b_parity_obstruction
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T16:15:06.016977+00:00
-- url     : https://prove2.me/submissions/222cbdff-4c3d-4de1-b501-a5a34c990944

import Definitions.hex_b4.hex_59.Def_Immanant2QuotientRG_92ZVHX

open Immanant2QuotientRG

theorem solution (k : Nat) :
    (-1 : Int) ^ (2 * k + 1) = -1 ∧ (-1 : Int) ^ (2 * k + 1) < 0 := by
  have hev : ∀ m : Nat, (-1 : Int) ^ (2 * m) = 1 := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      have hstep : 2 * (m + 1) = 2 * m + 1 + 1 := by omega
      rw [hstep, Int.pow_succ, Int.pow_succ, ih]
      decide
  have hodd : (-1 : Int) ^ (2 * k + 1) = -1 := by
    rw [Int.pow_succ, hev k]
    decide
  refine ⟨hodd, ?_⟩
  rw [hodd]
  decide
