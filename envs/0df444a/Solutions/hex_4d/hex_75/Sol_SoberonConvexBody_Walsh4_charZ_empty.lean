-- Prove2me | solution 1 for SoberonConvexBody.Walsh4.charZ_empty
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T22:54:22.399532+00:00
-- url     : https://prove2.me/submissions/3f1739cf-dd12-40bc-b9e1-0748e6b6be15

import Mathlib
import Definitions.hex_e6.hex_51.Def_SoberonConvexBody_Walsh4

set_option autoImplicit true
noncomputable section
open SoberonConvexBody
open SoberonConvexBody.Walsh4
open scoped BigOperators
set_option maxRecDepth 200000
set_option maxHeartbeats 0
namespace SoberonConvexBody.Walsh4
theorem _root_.solution (s : Pattern) : charZ ∅ s = 1 := by
  simp [charZ]
end SoberonConvexBody.Walsh4
