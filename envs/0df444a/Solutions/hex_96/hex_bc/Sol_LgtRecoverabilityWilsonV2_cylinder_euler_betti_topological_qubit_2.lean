-- Prove2me | solution 2 for LgtRecoverabilityWilsonV2.cylinder_euler_betti_topological_qubit
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T06:58:29.433156+00:00
-- url     : https://prove2.me/submissions/21a30c2e-4532-4637-acd1-3e11375b796d

import Definitions.hex_7e.hex_09.Def_LgtRecoverabilityWilsonV2_8DTTKP

open LgtRecoverabilityWilsonV2

theorem solution (Lx Ly : Nat) (hLx : 1 ≤ Lx) (hLy : 1 ≤ Ly) :
    let V := (Lx + 1) * Ly
    let E := (2 * Lx + 1) * Ly
    let P := Lx * Ly
    E + 1 = V + P + 1 ∧ 1 ≤ V := by
  have h1 : (2 * Lx + 1) * Ly = (Lx + 1) * Ly + Lx * Ly := by
    rw [← Nat.add_mul]
    have hcoeff : 2 * Lx + 1 = (Lx + 1) + Lx := by omega
    rw [hcoeff]
  have hV : 0 < (Lx + 1) * Ly := Nat.mul_pos (by omega) (by omega)
  constructor
  · omega
  · omega
