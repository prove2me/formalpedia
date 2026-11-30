-- Prove2me | solution 1 for WilliamsonShmoys.planar_drawing_triangulation_extension__p2m_48fd94ac_39d1_4989_ad8e_5c8896a37126_a1
-- status  : ACCEPTED   (prove)
-- author  : @Eyal1990
-- created : 2026-11-02T16:21:06.719194+00:00
-- url     : https://prove2.me/submissions/b1fb3ab6-f351-4687-b469-b70353bf43b0

import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn
import Theorems.hex_9c.hex_97.Thm_WilliamsonShmoys_planar_drawing_triangulation_extension__p2m_55bcde83_43a5_4c62_ba9b_1744a34b8f86_a1
import Mathlib

set_option autoImplicit false

theorem solution
    {V : Type} [Fintype V] [LinearOrder V]
    (H : SimpleGraph V) (hH : WilliamsonShmoys.HasPlanarDrawingOn H)
    (hcard : 3 <= Fintype.card V) :
    letI : forall (K : SimpleGraph V), DecidableRel K.Adj :=
      fun K => Classical.decRel K.Adj
    Exists fun K : SimpleGraph V =>
      H.edgeFinset.card <= K.edgeFinset.card /\
      K.edgeFinset.card + 6 = 3 * Fintype.card V := by
  classical
  letI : forall (K : SimpleGraph V), DecidableRel K.Adj :=
    fun K => Classical.decRel K.Adj
  obtain ⟨K, hK⟩ :=
    WilliamsonShmoys.planar_drawing_triangulation_extension__p2m_55bcde83_43a5_4c62_ba9b_1744a34b8f86_a1 H hH hcard
  have hk := @hK (Classical.decRel K.Adj)
  refine ⟨K, Finset.card_le_card hk.1, ?_⟩
  omega
