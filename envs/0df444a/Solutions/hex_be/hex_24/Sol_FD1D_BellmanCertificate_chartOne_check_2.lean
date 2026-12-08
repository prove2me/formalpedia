-- Prove2me | solution 2 for FD1D.BellmanCertificate.chartOne_check
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T00:46:51.525677+00:00
-- url     : https://prove2.me/submissions/485925d6-0f48-4428-ab9a-ad45f11f735b

import Mathlib
import Definitions.hex_e7.hex_81.Def_FD1D_PolynomialCertificate
set_option autoImplicit true
open FD1D
open FD1D.BellmanCertificate
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem solution : allNonnegative3 chartOne = true := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
