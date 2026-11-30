-- Prove2me | solution 1 for WilliamsonShmoys.edge_maximal_planar_edge_count_20261026
-- status  : ACCEPTED   (prove)
-- author  : @Eyal1990
-- created : 2026-10-26T03:35:04.033124+00:00
-- url     : https://prove2.me/submissions/4741eddd-7d35-436c-9e01-0dd185198d8f

import Mathlib
import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn
import Theorems.hex_8b.hex_83.Thm_WilliamsonShmoys_edge_maximal_planar_edge_count_upper
import Theorems.hex_95.hex_c5.Thm_WilliamsonShmoys_edge_maximal_planar_edge_count_lower

open WilliamsonShmoys

theorem solution
    {V : Type} [Fintype V] [LinearOrder V]
    (H : SimpleGraph V)
    (hH : WilliamsonShmoys.HasPlanarDrawingOn H)
    (hmax : ∀ J : SimpleGraph V,
      WilliamsonShmoys.HasPlanarDrawingOn J →
      (∀ ⦃u v : V⦄, H.Adj u v → J.Adj u v) → J = H)
    (hV : 3 ≤ Fintype.card V) :
    H.edgeSet.ncard = 3 * Fintype.card V - 6 := by
  apply le_antisymm
  · exact WilliamsonShmoys.edge_maximal_planar_edge_count_upper H hH hV
  · exact WilliamsonShmoys.edge_maximal_planar_edge_count_lower H hH hmax hV