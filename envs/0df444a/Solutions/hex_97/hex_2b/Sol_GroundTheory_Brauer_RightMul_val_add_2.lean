-- Prove2me | solution 2 for GroundTheory.Brauer.RightMul.val_add
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:14:27.559971+00:00
-- url     : https://prove2.me/submissions/0d57e65b-4ca3-4c6f-bdc4-3c050e9f425e

import Mathlib
import Definitions.hex_be.hex_52.Def_GroundTheory_Brauer_BaseChange
import Definitions.hex_b7.hex_97.Def_GroundTheory_Brauer_DoubleCentralizer
import Definitions.hex_6a.hex_57.Def_GroundTheory_Brauer_Degree
import Definitions.hex_8d.hex_1a.Def_GroundTheory_Brauer_Splitting
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Brauer
open TensorProduct Module
universe u v w
variable {K : Type*} [Field K] {A : Type*} [Ring A] [Algebra K A] {L : Type*} [Field L]
  [Algebra K L]
open GroundTheory.Brauer.RightMul
variable (ι : L →ₐ[K] A)
theorem solution (x y : RightMul ι) : (x + y).val = x.val + y.val := by 
  first | rfl | exact map_add _ _ _
