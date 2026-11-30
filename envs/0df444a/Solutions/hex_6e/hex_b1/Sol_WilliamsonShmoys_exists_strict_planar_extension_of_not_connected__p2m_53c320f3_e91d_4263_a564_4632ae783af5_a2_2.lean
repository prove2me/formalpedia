-- Prove2me | solution 2 for WilliamsonShmoys.exists_strict_planar_extension_of_not_connected__p2m_53c320f3_e91d_4263_a564_4632ae783af5_a2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-11-24T05:03:32.519289+00:00
-- url     : https://prove2.me/submissions/5a9a7e34-50f4-47ac-b41d-bd152353dcdb

import Mathlib
import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn
import Theorems.hex_89.hex_8d.Thm_WilliamsonShmoys_planar_edge_count_upper_bound_ef555edc
import Theorems.hex_90.hex_59.Thm_WilliamsonShmoys_maximal_planar_drawingOn_connected
import Theorems.hex_e5.hex_e4.Thm_WilliamsonShmoys_maximal_planar_edge_count_for_edge_bound_ef555edc
import Theorems.hex_97.hex_cd.Thm_WilliamsonShmoys_exists_maximal_planar_supergraph_for_edge_bound_ef555edc
import Theorems.hex_6a.hex_fa.Thm_WilliamsonShmoys_planar_edge_extension_of_disconnected_drawing
import Theorems.hex_78.hex_2e.Thm_WilliamsonShmoys_planar_drawing_extension_for_edge_bound_ef555edc

set_option autoImplicit false
open WilliamsonShmoys
open scoped BigOperators

theorem solution
    {V : Type} [Fintype V] [LinearOrder V]
    (M : SimpleGraph V)
    (hcard : 3 ≤ Fintype.card V)
    (hM : HasPlanarDrawingOn M)
    (hdisc : ¬ M.Connected) :
    ∃ N : SimpleGraph V, M ≤ N ∧ HasPlanarDrawingOn N ∧ ¬ N ≤ M := by
  obtain ⟨J, h1, h2, h3⟩ := WilliamsonShmoys.planar_edge_extension_of_disconnected_drawing M hM hcard hdisc
  exact ⟨J, h1, h3, fun h => h2 (le_antisymm h h1)⟩
