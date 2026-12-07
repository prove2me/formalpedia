-- Prove2me | solution 2 for BKAR.Forest.ActiveExtension.singletonGrowth_firstStep
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:34:35.680778+00:00
-- url     : https://prove2.me/submissions/e9daabf5-7c9d-4542-a842-bc93a68a1939

import Definitions.hex_ea.hex_dd.Def_BKAR_OrderedBranch
import Definitions.hex_fb.hex_c6.Def_BKAR_OrderedTerminal
set_option autoImplicit false
noncomputable section
open BKAR
open BKAR.Forest
variable {V : Type*} [Fintype V] [DecidableEq V]
open BKAR.Forest.ActiveExtension
variable {F : Forest V} {e : Edge V}
theorem solution (h : ActiveExtension F e) :
    h.singletonGrowth.firstStep = h.extension := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
