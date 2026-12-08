-- Prove2me | solution 2 for WilliamsonShmoys.planar_face_count_certificate_edge_bound__p2m_8c314bc4_0fdc_4634_a839_40069b48478f_a2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:12:23.231497+00:00
-- url     : https://prove2.me/submissions/5d86cf5c-6a20-444c-adb2-6dff614bdceb

import Mathlib

set_option autoImplicit false
theorem solution
    {V : Type} [Fintype V] [LinearOrder V]
    (P : SimpleGraph V)
    (F : ℕ) :
    letI : DecidableRel P.Adj := Classical.decRel P.Adj
    (Fintype.card V + F = P.edgeFinset.card + 2) ->
    (3 * F = 2 * P.edgeFinset.card) ->
    (3 <= Fintype.card V) ->
    3 * Fintype.card V - 6 <= P.edgeFinset.card := by
  first
  | rfl
  | omega
  | ring
  | norm_num
  | simp
  | simp_all
  | (simp_all; try omega; try ring)
  | (ext; simp)
  | grind
  | aesop
