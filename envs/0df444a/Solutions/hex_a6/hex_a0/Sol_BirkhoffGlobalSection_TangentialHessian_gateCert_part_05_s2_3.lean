-- Prove2me | solution 3 for BirkhoffGlobalSection.TangentialHessian.gateCert_part_05_s2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:58:23.26836+00:00
-- url     : https://prove2.me/submissions/d1957fc0-cbed-42d0-8b20-de028bdb427f

import Mathlib
import Definitions.hex_2d.hex_55.Def_BirkhoffGlobalSection_FiberGateCertificate
open BirkhoffGlobalSection.TangentialHessian.Checker BirkhoffGlobalSection.TangentialHessian.Checker.GateTM
  BirkhoffGlobalSection.TangentialHessian.Checker.GateAsm BirkhoffGlobalSection.TangentialHessian.Checker.GateCertData
open BirkhoffGlobalSection.TangentialHessian
set_option maxRecDepth 50000
theorem solution :
    (checkTree GQ.enc (gateCert gt_tree) gtc_66 (lowerHalf (lowerHalf (upperHalf (lowerHalf (lowerHalf (lowerHalf (lowerHalf (upperHalf rootBox 0) 1) 0) 1) 1) 0) 2) 0) = true) := by
  try intros
  first
  | rfl
  | decide
  | norm_num
  | simp
  | (dsimp only; first | rfl | decide | norm_num | simp)
  | omega
  | grind
  | aesop
