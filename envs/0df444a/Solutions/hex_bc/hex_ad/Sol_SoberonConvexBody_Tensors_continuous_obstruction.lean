-- Prove2me | solution 1 for SoberonConvexBody.Tensors.continuous_obstruction
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:36:12.594354+00:00
-- url     : https://prove2.me/submissions/c4533a24-bca1-4a11-a6d6-7954966660f6

import Definitions.hex_f0.hex_37.Def_SoberonConvexBody_TensorZeroClassification
import Definitions.hex_dc.hex_1f.Def_SoberonConvexBody_Tensors

set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.Tensors
open Set
namespace SoberonConvexBody.Tensors
theorem _root_.solution (tau : Real) : Continuous (obstruction tau) := by
  unfold obstruction A A0 C B nForm mForm
  fun_prop
end SoberonConvexBody.Tensors
