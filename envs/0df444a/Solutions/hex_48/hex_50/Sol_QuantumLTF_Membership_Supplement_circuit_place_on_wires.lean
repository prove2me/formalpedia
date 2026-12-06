-- Prove2me | solution 1 for QuantumLTF.Membership.Supplement.circuit_place_on_wires
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-05T21:29:56.702931+00:00
-- url     : https://prove2.me/submissions/fc4ad6dd-571e-4fc2-ac58-b2aa23c0eff0

import Mathlib
import Definitions.hex_28.hex_af.Def_QuantumLTF_Membership_Supplement_thm49_primitives

set_option autoImplicit false
open QAlgorithms
open Thm49Primitives
theorem solution
    {S : Set Gate} {k n : ℕ} (w : Fin k ↪ Fin n) (c : Circuit S k) :
    let placed : Circuit S n := c.map (fun g => ⟨g.gate,g.mem,g.wires.trans w⟩)
    placed.size = c.size ∧ placed.unitary = embedOp c.unitary w := by
  let place (g : GateApp S k) : GateApp S n := ⟨g.gate,g.mem,g.wires.trans w⟩
  change Circuit.size (c.map place) = c.size ∧ Circuit.unitary (c.map place) = embedOp c.unitary w
  refine ⟨by simp [Circuit.size], ?_⟩
  induction c with
  | nil => simp only [List.map_nil, circuit_unitary_nil, embedOp_one]
  | cons g c ih =>
      rw [List.map_cons, circuit_unitary_cons, circuit_unitary_cons, ih, embedOp_mul]
      change _ * embedOp g.gate.mat (g.wires.trans w) =
        _ * embedOp (embedOp g.gate.mat g.wires) w
      rw [embedOp_embedOp]
