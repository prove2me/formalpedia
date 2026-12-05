-- Prove2me | solution 1 for WilliamsonShmoys.planar_drawing_euler_certificate_retry_917de119
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:21:49.598052+00:00
-- url     : https://prove2.me/submissions/1c94741a-35fe-4a76-85da-7b7472334a5f

import Theorems.hex_d9.hex_37.Thm_WilliamsonShmoys_planar_drawing_euler_certificate_repair4_917de119
import Mathlib
import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn

set_option autoImplicit false
theorem _root_.solution
    {V : Type} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V)
    (hDraw : WilliamsonShmoys.HasPlanarDrawingOn G)
    (hConn : G.Connected)
    (hCard : 3 <= Fintype.card V) :
    ∃ (F : Type) (instF : Fintype F) (boundaryLength : F → ℕ),
      (∀ f : F, 3 <= boundaryLength f) ∧
      Finset.sum (@Finset.univ F instF) boundaryLength = 2 * G.edgeSet.ncard ∧
      Fintype.card V + @Fintype.card F instF = G.edgeSet.ncard + 2 := by
  first | exact (_root_.WilliamsonShmoys.planar_drawing_euler_certificate_repair4_917de119 G hDraw hConn hCard) | apply _root_.WilliamsonShmoys.planar_drawing_euler_certificate_repair4_917de119 <;> assumption
