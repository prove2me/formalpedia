-- Prove2me | solution 1 for CartanKillingDeligneQuantumRicci.deligne_universal_four_eigenvalues
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T09:32:02.145213+00:00
-- url     : https://prove2.me/submissions/c05c60e1-c140-4492-8b35-b6c5e50abd90

import Mathlib

theorem solution (hv V : Int) :
    let T := hv - 3
    let r := 2 * T + 2
    let c0D := (2 + 2 * r + T) * (hv + 6) - (16 * (hv + 6) - 108)
    let c1D := -2 * (hv + 6) - (4 * (hv + 6) - 24)
    let c2D := 2 * (hv + 6) - 12
    let c3D := 2 * (hv + 6)
    V * (c0D + T * c1D + T * c2D + c3D) - 4 * (hv + 6) * (V - 1)
      = ((hv - 3) * V + 4) * (hv + 6) ∧
    3 * c0D + T * c1D - T * c2D - 3 * c3D = 7 * (hv - 3) * (hv + 6) ∧
    c0D - c1D - c2D + c3D = (5 * hv - 19) * (hv + 6) + 96 ∧
    c0D - 3 * c1D + 3 * c2D - c3D = (5 * hv - 3) * (hv + 6) := by
  intro T r c0D c1D c2D c3D
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [T, r, c0D, c1D, c2D, c3D] <;> ring
