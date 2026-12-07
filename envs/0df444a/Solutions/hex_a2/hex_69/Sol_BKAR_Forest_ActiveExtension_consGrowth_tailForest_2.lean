-- Prove2me | solution 2 for BKAR.Forest.ActiveExtension.consGrowth_tailForest
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:09:52.732263+00:00
-- url     : https://prove2.me/submissions/cd46f30b-d71a-4ea5-a3a1-17fbab0c0f16

import Definitions.hex_fb.hex_c6.Def_BKAR_OrderedTerminal
import Definitions.hex_72.hex_4d.Def_BKAR_OrderedRecursion
import Theorems.hex_9f.hex_7c.Thm_BKAR_OrderedSimplexParams_tail

set_option autoImplicit false
noncomputable section
open BKAR
open BKAR.Forest
variable {V : Type*} [Fintype V] [DecidableEq V]
open BKAR.Forest.ActiveExtension
variable {F G : Forest V} {e : Edge V} {order : List (Edge V)}
theorem solution (h : ActiveExtension F e)
    (tail : OrderedGrowth h.forest order G) :
    (h.consGrowth tail).tailForest = h.forest := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
