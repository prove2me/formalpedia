-- Prove2me | solution 1 for WilliamsonShmoys.planar_drawing_edge_bound__p2m_710ae9cd_06e1_4ca5_a820_3c02fa6bdb35_a1
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Eyal1990
-- created : 2026-11-01T01:34:57.352196+00:00
-- url     : https://prove2.me/submissions/11791d12-d304-4ee0-bf8d-b662cdf8972f
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn
import Theorems.hex_79.hex_2d.Thm_WilliamsonShmoys_connected_planar_edge_bound__p2m_b9db41c8_79f8_4b68_86df_fe1252530a28_a1
import Theorems.hex_f9.hex_b8.Thm_WilliamsonShmoys_planar_connected_supergraph__p2m_b9db41c8_79f8_4b68_86df_fe1252530a28_a1
import Mathlib

open WilliamsonShmoys
set_option autoImplicit false

theorem solution
    {V : Type} [Fintype V] [LinearOrder V]
    (H : SimpleGraph V) (hH : HasPlanarDrawingOn H)
    (hcard : 3 ≤ Fintype.card V) :
    letI : DecidableRel H.Adj := Classical.decRel H.Adj
    H.edgeFinset.card ≤ 3 * Fintype.card V - 6 := by
  classical
  letI : DecidableRel H.Adj := Classical.decRel H.Adj
  obtain ⟨K, hHK, hKconn, hKplanar⟩ :=
    WilliamsonShmoys.planar_connected_supergraph__p2m_b9db41c8_79f8_4b68_86df_fe1252530a28_a1
      H hH
  have hKbound :=
    WilliamsonShmoys.connected_planar_edge_bound__p2m_b9db41c8_79f8_4b68_86df_fe1252530a28_a1
      K hKconn hKplanar hcard
  calc
    H.edgeFinset.card ≤ K.edgeFinset.card :=
      Finset.card_le_card (SimpleGraph.edgeFinset_mono hHK)
    _ ≤ 3 * Fintype.card V - 6 := hKbound