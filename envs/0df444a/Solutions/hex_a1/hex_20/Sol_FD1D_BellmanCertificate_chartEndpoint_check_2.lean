-- Prove2me | solution 2 for FD1D.BellmanCertificate.chartEndpoint_check
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:54:15.125971+00:00
-- url     : https://prove2.me/submissions/7c51f28c-806b-48c0-9a90-3950441097dd

import Mathlib
import Definitions.hex_e7.hex_81.Def_FD1D_PolynomialCertificate
set_option autoImplicit true
open FD1D
open FD1D.BellmanCertificate
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem solution : allNonnegative3 chartEndpoint = true := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
