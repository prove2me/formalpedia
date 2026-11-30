-- Prove2me | solution 1 for WilliamsonShmoys.maximal_planar_edge_lower_bound_repair_20261026
-- status  : ACCEPTED   (prove)
-- author  : @Eyal1990
-- created : 2026-10-26T05:55:53.050788+00:00
-- url     : https://prove2.me/submissions/6b198b3d-0eb3-4f90-965c-f6e1a92a0630

import Mathlib
import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn
import Theorems.hex_41.hex_39.Thm_WilliamsonShmoys_planar_drawing_on_triangulation_completion

open WilliamsonShmoys

set_option autoImplicit false

theorem solution
    {V : Type} [Fintype V] [LinearOrder V]
    (K : SimpleGraph V)
    (hV : 3 ≤ Fintype.card V)
    (hK : WilliamsonShmoys.HasPlanarDrawingOn K)
    (hmax : ∀ L : SimpleGraph V,
      Set.Subset K.edgeSet L.edgeSet →
      WilliamsonShmoys.HasPlanarDrawingOn L →
      K.edgeSet = L.edgeSet) :
    3 * Fintype.card V ≤ K.edgeSet.ncard + 6 := by
  obtain ⟨L, hKL, hL, hcount⟩ :=
    WilliamsonShmoys.planar_drawing_on_triangulation_completion K hV hK
  have hEq : K.edgeSet = L.edgeSet := hmax L hKL hL
  rw [← hEq] at hcount
  exact hcount.le
