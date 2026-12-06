-- Prove2me | solution 1 for WilliamsonShmoys.planarDrawingOn_nonacyclic_face_count
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T18:16:45.440248+00:00
-- url     : https://prove2.me/submissions/699e6761-5870-47d3-8a5a-95085cc89834

import Theorems.hex_bd.hex_db.Thm_WilliamsonShmoys_connected_planar_drawing_euler_certificate__p2m_9f456864_72ae_4080_90f1_6ccbf874f47a_a2
import Mathlib
import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn
open WilliamsonShmoys
theorem _root_.solution
    {V : Type} [Fintype V] [LinearOrder V]
    (X : SimpleGraph V)
    (hdraw : WilliamsonShmoys.HasPlanarDrawingOn X)
    (hCard : 3 ≤ Fintype.card V)
    (hconn : X.Connected)
    (hcyclic : ¬ X.IsAcyclic) :
    ∃ f : ℕ, Fintype.card V + f = X.edgeSet.ncard + 2 ∧
      3 * f ≤ 2 * X.edgeSet.ncard := by
  exact (_root_.WilliamsonShmoys.connected_planar_drawing_euler_certificate__p2m_9f456864_72ae_4080_90f1_6ccbf874f47a_a2 X hconn hdraw hCard)
