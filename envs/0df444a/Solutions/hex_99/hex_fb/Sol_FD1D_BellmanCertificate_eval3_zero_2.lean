-- Prove2me | solution 2 for FD1D.BellmanCertificate.eval3_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T04:47:07.72839+00:00
-- url     : https://prove2.me/submissions/ebc1d3c1-3142-4631-acaa-919ef5a0b1c1

import Mathlib
import Definitions.hex_e7.hex_81.Def_FD1D_PolynomialCertificate
set_option autoImplicit true
open FD1D
open FD1D.BellmanCertificate
set_option maxHeartbeats 120000
theorem solution (u v z : ℝ) : eval3 0 u v z = 0 := by
  try intros
  first | rfl | trivial | simp | (ext; simp) | omega | norm_num | simp_all
