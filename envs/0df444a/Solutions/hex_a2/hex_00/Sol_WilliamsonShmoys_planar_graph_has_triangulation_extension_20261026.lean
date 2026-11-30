-- Prove2me | solution 1 for WilliamsonShmoys.planar_graph_has_triangulation_extension_20261026
-- status  : ACCEPTED   (prove)
-- author  : @Eyal1990
-- created : 2026-10-26T01:16:23.308973+00:00
-- url     : https://prove2.me/submissions/6d470237-bbc2-40be-9f97-38a0d6f0d87a

import Mathlib
import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn
import Theorems.hex_cf.hex_5d.Thm_WilliamsonShmoys_planar_graph_has_edge_maximal_supergraph_20261026
import Theorems.hex_44.hex_4a.Thm_WilliamsonShmoys_maximal_planar_graph_edge_count_20261026

set_option autoImplicit false

open WilliamsonShmoys

theorem solution
    {V : Type} [Fintype V] [LinearOrder V]
    (H : SimpleGraph V)
    (hH : WilliamsonShmoys.HasPlanarDrawingOn H)
    (hV : 3 ≤ Fintype.card V) :
    ∃ K : SimpleGraph V,
      H ≤ K ∧
      WilliamsonShmoys.HasPlanarDrawingOn K ∧
      K.edgeSet.ncard = 3 * Fintype.card V - 6 := by
  obtain ⟨K, hHK, hK, hMax⟩ :=
    WilliamsonShmoys.planar_graph_has_edge_maximal_supergraph_20261026 H hH
  refine ⟨K, hHK, hK, ?_⟩
  exact WilliamsonShmoys.maximal_planar_graph_edge_count_20261026 K hK hV hMax
