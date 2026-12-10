-- Prove2me | solution 1 for GaussianEllipticWickTuran.int_mul4
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T02:59:30.874564+00:00
-- url     : https://prove2.me/submissions/abd63a1d-bcc7-431a-8f12-efeae41f17b0

import Definitions.hex_99.hex_e6.Def_GaussianEllipticWickTuran_9NCB4D

open GaussianEllipticWickTuran

theorem solution (a b c d : Int) : (a * b) * (c * d) = (a * c) * (b * d) := by
  rw [Int.mul_assoc, Int.mul_left_comm b c d, ← Int.mul_assoc]
