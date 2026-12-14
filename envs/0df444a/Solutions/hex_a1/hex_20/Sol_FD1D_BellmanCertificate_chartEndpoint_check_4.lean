-- Prove2me | solution 4 for FD1D.BellmanCertificate.chartEndpoint_check
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:13:20.081621+00:00
-- url     : https://prove2.me/submissions/0e733f3c-2021-4f98-992f-23e83d70dbc4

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
theorem solution : allNonnegative3 chartEndpoint = true := by
  first | rfl | decide
