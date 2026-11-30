-- Prove2me | solution 1 for SoberonConvexBody.Walsh4.charZ_orthogonality
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T22:55:18.156457+00:00
-- url     : https://prove2.me/submissions/0a497ad4-c51a-4471-97d8-e769ce4e9b63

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
theorem _root_.solution :
    ∀ s t : Pattern,
      (∑ I : Index, charZ I s * charZ I t) = if s = t then 16 else 0 := by
  decide
end SoberonConvexBody.Walsh4
