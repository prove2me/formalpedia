-- Prove2me | solution 1 for WilliamsonShmoys.planar_edgeCount_upper__p2m_4c527512_1622_4d01_a868_d6bc284410d2_a1
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Eyal1990
-- created : 2026-11-01T07:55:03.86284+00:00
-- url     : https://prove2.me/submissions/5152bcdd-b0d8-4db3-a1da-3bb3083aa22a
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn
import Theorems.hex_f3.hex_6d.Thm_WilliamsonShmoys_planar_edgeCount_upper_connected__p2m_4d9d61b3_a3d4_4adb_a77f_fb6a2cb8e8dc_a1
import Theorems.hex_b6.hex_f7.Thm_WilliamsonShmoys_planar_drawing_connected_supergraph__p2m_4d9d61b3_a3d4_4adb_a77f_fb6a2cb8e8dc_a1
import Mathlib

open WilliamsonShmoys
set_option autoImplicit false

theorem solution
    {V : Type} [Fintype V] [LinearOrder V]
    (K : SimpleGraph V) [DecidableRel K.Adj]
    (hK : HasPlanarDrawingOn K)
    (hn : 3 ≤ Fintype.card V) :
    K.edgeFinset.card ≤ 3 * Fintype.card V - 6 := by
  classical
  obtain ⟨H, hKH, hHconn, hHdraw⟩ :=
    WilliamsonShmoys.planar_drawing_connected_supergraph__p2m_4d9d61b3_a3d4_4adb_a77f_fb6a2cb8e8dc_a1
      K hK
  have hcard : K.edgeFinset.card ≤ H.edgeFinset.card :=
    Finset.card_le_card (SimpleGraph.edgeFinset_mono hKH)
  exact hcard.trans
    (WilliamsonShmoys.planar_edgeCount_upper_connected__p2m_4d9d61b3_a3d4_4adb_a77f_fb6a2cb8e8dc_a1
      H hHdraw hHconn hn)