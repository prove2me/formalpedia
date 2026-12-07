-- Prove2me | solution 2 for GlobalTheory.NegSpace.neg_rank
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:12:13.419698+00:00
-- url     : https://prove2.me/submissions/648e9aeb-6a1b-4781-98f6-d8af7f117628

import Mathlib
import Definitions.hex_28.hex_e3.Def_Formalism_LocalRingCardinality_DataSpaces
import Definitions.hex_96.hex_d4.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_NegGram
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField
open GlobalTheory GlobalTheory.NegSpace
variable {E : Type} [Field E] [NumberField E] [StarRing E]
theorem solution (W : HSpace E) : (neg W).rank = W.rank := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
