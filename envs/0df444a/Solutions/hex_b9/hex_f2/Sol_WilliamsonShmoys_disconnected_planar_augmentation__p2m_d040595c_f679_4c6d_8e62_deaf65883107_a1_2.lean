-- Prove2me | solution 2 for WilliamsonShmoys.disconnected_planar_augmentation__p2m_d040595c_f679_4c6d_8e62_deaf65883107_a1
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Eyal1990
-- created : 2026-10-30T06:31:01.187279+00:00
-- url     : https://prove2.me/submissions/e81492a6-947f-4c18-a0a1-1e3bd7577abd
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn
import Theorems.hex_cb.hex_1e.Thm_WilliamsonShmoys_disconnected_vertex_partition__p2m_b9f24409_3d4f_491d_a7d1_53a879b4d6a5_a3
import Theorems.hex_32.hex_d0.Thm_WilliamsonShmoys_join_separated_planar_parts__p2m_b9f24409_3d4f_491d_a7d1_53a879b4d6a5_a2

set_option autoImplicit false
open WilliamsonShmoys

theorem solution
    {V : Type} [Fintype V] [LinearOrder V]
    (M : SimpleGraph V)
    (hM : WilliamsonShmoys.HasPlanarDrawingOn M)
    (hDisc : ¬ M.Connected)
    (hV : 3 ≤ Fintype.card V) :
    ∃ N : SimpleGraph V, M ≤ N ∧ N ≠ M ∧ WilliamsonShmoys.HasPlanarDrawingOn N := by
  obtain ⟨A, hA, hAc, hSep⟩ :=
    WilliamsonShmoys.disconnected_vertex_partition__p2m_b9f24409_3d4f_491d_a7d1_53a879b4d6a5_a3 M hDisc hV
  exact WilliamsonShmoys.join_separated_planar_parts__p2m_b9f24409_3d4f_491d_a7d1_53a879b4d6a5_a2
    M A hA hAc hSep hM