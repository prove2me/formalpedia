-- Prove2me | solution 1 for SoberonConvexBody.Tensors.B_swap_13
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:36:54.141143+00:00
-- url     : https://prove2.me/submissions/7c5d170f-3909-40b8-a7d6-04b96c33fff0

import Definitions.hex_2c.hex_24.Def_SoberonConvexBody_FrameBasics
import Definitions.hex_df.hex_65.Def_SoberonConvexBody_TensorLocal
import Definitions.hex_f0.hex_37.Def_SoberonConvexBody_TensorZeroClassification
import Theorems.hex_a4.hex_3a.Thm_SoberonConvexBody_Tensors_B_swap_12
import Theorems.hex_4e.hex_f5.Thm_SoberonConvexBody_Tensors_B_swap_23


set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.Tensors
open Set
open scoped BigOperators
set_option maxRecDepth 20000
set_option maxHeartbeats 0
namespace SoberonConvexBody.Tensors
theorem _root_.solution (w x y z : E4) : B w x y z = B y x w z := by
  rw [B_swap_12, B_swap_23, B_swap_12]
end SoberonConvexBody.Tensors
