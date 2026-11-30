-- Prove2me | solution 1 for WilliamsonShmoys.planar_graph_has_triangulated_extension_maximal_extension
-- status  : ACCEPTED   (prove)
-- author  : @Eyal1990
-- created : 2026-10-26T01:22:47.68252+00:00
-- url     : https://prove2.me/submissions/736dae56-b37c-49be-8bdd-5b762b3246ce

import Mathlib
import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn
import Theorems.hex_84.hex_a8.Thm_WilliamsonShmoys_exists_maximal_member_above_of_finite
import Theorems.hex_5e.hex_73.Thm_WilliamsonShmoys_planarDrawingOn_of_le

set_option autoImplicit false

theorem solution
    {V : Type} [Fintype V] [LinearOrder V]
    (H : SimpleGraph V)
    (hH : WilliamsonShmoys.HasPlanarDrawingOn H)
    (hV : 3 ≤ Fintype.card V) :
    ∃ K : SimpleGraph V,
      H ≤ K ∧ WilliamsonShmoys.HasPlanarDrawingOn K ∧
        (∀ L : SimpleGraph V, K ≤ L →
          WilliamsonShmoys.HasPlanarDrawingOn L → L = K) := by
  classical
  have hdown : ∀ {G K : SimpleGraph V}, G ≤ K →
      WilliamsonShmoys.HasPlanarDrawingOn K →
      WilliamsonShmoys.HasPlanarDrawingOn G := by
    intro G K hGK hK
    exact WilliamsonShmoys.planarDrawingOn_of_le hGK hK
  obtain ⟨K, hHK, hK, hmax⟩ :=
    WilliamsonShmoys.exists_maximal_member_above_of_finite
      WilliamsonShmoys.HasPlanarDrawingOn hdown H hH
  exact ⟨K, hHK, hK, fun L hKL hL => hmax L hKL hL⟩