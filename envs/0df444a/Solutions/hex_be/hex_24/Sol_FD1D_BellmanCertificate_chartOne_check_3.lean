-- Prove2me | solution 3 for FD1D.BellmanCertificate.chartOne_check
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:12:29.856185+00:00
-- url     : https://prove2.me/submissions/05915080-9a12-4f92-9d24-6d85f9e31d01

import Mathlib
import Definitions.hex_e7.hex_81.Def_FD1D_PolynomialCertificate
set_option autoImplicit true
open FD1D
open FD1D.BellmanCertificate
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : allNonnegative3 chartOne = true := by
  first | rfl | decide
