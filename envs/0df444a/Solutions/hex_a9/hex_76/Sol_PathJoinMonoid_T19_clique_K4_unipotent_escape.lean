-- Prove2me | solution 1 for PathJoinMonoid.T19_clique_K4_unipotent_escape
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T15:32:34.095772+00:00
-- url     : https://prove2.me/submissions/a2e1c748-c366-4e86-b750-ddf3df07215b

import Definitions.hex_96.hex_d3.Def_PathJoinMonoidCert_8Z6TNR
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open PathJoinMonoid

theorem solution (k : Nat) :
    mpow ⟨-3, -2, 2, 1⟩ k =
      ⟨neg1pow k * (2 * (k : Int) + 1), neg1pow k * (2 * (k : Int)),
       neg1pow k * (-(2 * (k : Int))), neg1pow k * (1 - 2 * (k : Int))⟩ := by
  induction k with
  | zero => rfl
  | succ n ih =>
    simp only [mpow, ih, mul, neg1pow]
    push_cast
    congr 1 <;> ring
