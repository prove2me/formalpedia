-- Prove2me | solution 1 for WilliamsonShmoys.maximal_drawable_edge_count_from_arc_drawing
-- status  : ACCEPTED   (prove)
-- author  : @Eyal1990
-- created : 2026-10-26T20:22:47.411619+00:00
-- url     : https://prove2.me/submissions/b139b5ce-e862-4ce2-b15c-5fcb2ea52bb0

import Mathlib
import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn
import Theorems.hex_e2.hex_10.Thm_WilliamsonShmoys_planar_completion_at_edge_bound

set_option autoImplicit false

theorem solution
    {V : Type} [Fintype V] [LinearOrder V]
    (M : SimpleGraph V) (hV : 3 ≤ Fintype.card V)
    (hM : WilliamsonShmoys.HasPlanarDrawingOn M)
    (hmax : ∀ N : SimpleGraph V, M ≤ N →
      WilliamsonShmoys.HasPlanarDrawingOn N → N = M) :
    M.edgeSet.ncard = 3 * Fintype.card V - 6 := by
  obtain ⟨N, hMN, hN, hcount⟩ :=
    WilliamsonShmoys.planar_completion_at_edge_bound M hV hM
  have hNM : N = M := hmax N hMN hN
  simpa [hNM] using hcount