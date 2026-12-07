-- Prove2me | solution 2 for BKAR.Forest.ActiveExtension.singletonGrowth_eq_consGrowth_nil
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:49:49.813026+00:00
-- url     : https://prove2.me/submissions/7ba9690a-2eed-4411-b06a-ceeecd17fb3b

import Definitions.hex_fb.hex_c6.Def_BKAR_OrderedTerminal
import Definitions.hex_72.hex_4d.Def_BKAR_OrderedRecursion
set_option autoImplicit false
noncomputable section
open BKAR
open BKAR.Forest
variable {V : Type*} [Fintype V] [DecidableEq V]
open BKAR.Forest.ActiveExtension
variable {F G : Forest V} {e : Edge V} {order : List (Edge V)}
theorem solution (h : ActiveExtension F e) :
    h.singletonGrowth = h.consGrowth (OrderedGrowth.nil h.forest) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
