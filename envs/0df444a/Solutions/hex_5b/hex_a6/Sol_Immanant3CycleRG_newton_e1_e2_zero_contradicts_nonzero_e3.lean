-- Prove2me | solution 1 for Immanant3CycleRG.newton_e1_e2_zero_contradicts_nonzero_e3
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T18:59:17.589318+00:00
-- url     : https://prove2.me/submissions/39539c49-04b2-403b-a78a-57ceb5140ef0

import Mathlib
import Definitions.hex_71.hex_92.Def_Immanant3CycleRG_9HAAW5

open Immanant3CycleRG

theorem tri2 (r : Nat) : 2 * tri r = r * (r + 1) := by
  unfold tri
  have := Nat.even_mul_succ_self r
  obtain ⟨k, hk⟩ := this
  omega

theorem solution (r : Nat) (hr : 2 ≤ r) :
    let c : Int := (tri r : Int)
    (0 : Int) * 0 - 2 * 0 = 0 ∧ -(c * (c - 1)) ≠ 0 ∧ -(c * (c - 1)) ≤ -6 := by
  intro c
  have h := tri2 r
  have : 6 ≤ r * (r + 1) := by nlinarith
  have h3 : (3 : Int) ≤ c := by
    have : 3 ≤ tri r := by omega
    show (3:Int) ≤ (tri r : Int)
    exact_mod_cast this
  refine ⟨by norm_num, ?_, ?_⟩ <;> nlinarith
