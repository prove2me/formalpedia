-- Prove2me | solution 1 for WilliamsonShmoys.edge_bound_of_drawing_maximal
-- status  : ACCEPTED   (prove)
-- author  : @Eyal1990
-- created : 2026-10-26T13:54:11.329575+00:00
-- url     : https://prove2.me/submissions/b2c49417-56fe-4909-9b2a-81d831aed07a

import Mathlib
import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn
import Theorems.hex_f0.hex_7a.Thm_WilliamsonShmoys_planar_augmentation_to_edge_bound

set_option autoImplicit false

open WilliamsonShmoys

theorem solution
    {V : Type} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V)
    (hCard : 3 <= Fintype.card V)
    (hG : WilliamsonShmoys.HasPlanarDrawingOn G)
    (hmax : ∀ S : SimpleGraph V,
      WilliamsonShmoys.HasPlanarDrawingOn S →
      G.edgeSet ⊆ S.edgeSet →
      G.edgeSet = S.edgeSet) :
    G.edgeSet.ncard + 6 >= 3 * Fintype.card V := by
  obtain ⟨S, hS, hSub, hcount⟩ :=
    WilliamsonShmoys.planar_augmentation_to_edge_bound G hCard hG
  have hEq : G.edgeSet = S.edgeSet := hmax S hS hSub
  have hcount' : G.edgeSet.ncard + 6 = 3 * Fintype.card V := by
    simpa [hEq] using hcount
  omega