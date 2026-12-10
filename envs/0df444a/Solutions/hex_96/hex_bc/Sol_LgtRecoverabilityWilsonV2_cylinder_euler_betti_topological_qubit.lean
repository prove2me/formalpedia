-- Prove2me | solution 1 for LgtRecoverabilityWilsonV2.cylinder_euler_betti_topological_qubit
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T06:54:47.54574+00:00
-- url     : https://prove2.me/submissions/9fcdf858-c0cf-4751-a4ac-2a089cd425a1

import Mathlib.Tactic.Ring
import Definitions.hex_7e.hex_09.Def_LgtRecoverabilityWilsonV2_8DTTKP

open LgtRecoverabilityWilsonV2

theorem solution (Lx Ly : Nat) (hLx : 1 ≤ Lx) (hLy : 1 ≤ Ly) :
    let V := (Lx + 1) * Ly
    let E := (2 * Lx + 1) * Ly
    let P := Lx * Ly
    E + 1 = V + P + 1 ∧ 1 ≤ V := by
  intro V E P
  refine ⟨?_, Nat.mul_pos (by omega) hLy⟩
  simp only [V, E, P]
  ring
