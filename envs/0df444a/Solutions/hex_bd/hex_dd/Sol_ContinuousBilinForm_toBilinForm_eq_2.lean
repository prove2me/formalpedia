-- Prove2me | solution 2 for ContinuousBilinForm.toBilinForm_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:55:59.024222+00:00
-- url     : https://prove2.me/submissions/d268c61e-c7fa-4030-b6f1-4e1d42607fd1

import Definitions.hex_5f.hex_33.Def_BrownianMotion_Auxiliary_ContinuousBilinForm_F000_BM8fd8dc52


/-!
# Continuous bilinear forms
-/


open Module
open scoped Matrix

open ContinuousBilinForm

variable {𝕜 E n : Type*} [NormedAddCommGroup E]



variable [RCLike 𝕜] [NormedSpace 𝕜 E]

variable (f : ContinuousBilinForm 𝕜 E) (b : Basis n 𝕜 E)
theorem solution : f.toBilinForm = ContinuousLinearMap.toBilinForm f := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
