-- Prove2me | solution 2 for SoberonConvexBody.Tensors.continuous_reframe
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:32:49.71131+00:00
-- url     : https://prove2.me/submissions/33967bd5-f8ba-46a0-8faf-f70c0d233e0a

import Definitions.hex_2c.hex_24.Def_SoberonConvexBody_FrameBasics
import Definitions.hex_df.hex_65.Def_SoberonConvexBody_TensorLocal
import Definitions.hex_f0.hex_37.Def_SoberonConvexBody_TensorZeroClassification
set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.Tensors
open Set
open scoped BigOperators
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem solution (p : Equiv.Perm (Fin 4)) (s : Fin 4 -> Real) :
    Continuous (reframe p s) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold reframe; first | fun_prop | continuity | measurability | simp_all | aesop)
