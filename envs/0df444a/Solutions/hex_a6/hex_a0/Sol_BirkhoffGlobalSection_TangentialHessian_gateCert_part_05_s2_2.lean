-- Prove2me | solution 2 for BirkhoffGlobalSection.TangentialHessian.gateCert_part_05_s2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:18:13.321953+00:00
-- url     : https://prove2.me/submissions/3fa6527b-3dbc-4a26-a81e-4b7b62a39624

import Definitions.hex_2d.hex_55.Def_BirkhoffGlobalSection_FiberGateCertificate
open BirkhoffGlobalSection.TangentialHessian.Checker BirkhoffGlobalSection.TangentialHessian.Checker.GateTM
  BirkhoffGlobalSection.TangentialHessian.Checker.GateAsm BirkhoffGlobalSection.TangentialHessian.Checker.GateCertData
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open BirkhoffGlobalSection
theorem solution :
    (checkTree GQ.enc (gateCert gt_tree) gtc_66 (lowerHalf (lowerHalf (upperHalf (lowerHalf (lowerHalf (lowerHalf (lowerHalf (upperHalf rootBox 0) 1) 0) 1) 1) 0) 2) 0) = true) := by
  first | rfl | decide
