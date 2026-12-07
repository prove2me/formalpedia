-- Prove2me | solution 2 for Log.logged_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:00:28.989491+00:00
-- url     : https://prove2.me/submissions/91ab6ec4-2fc8-4b25-87f8-5f7b445e0670

import Definitions.hex_79.hex_81.Def_EventStructures_Prime_Configuration
import Definitions.hex_34.hex_8c.Def_EventStructures_Family_Log
import Definitions.hex_8d.hex_99.Def_EventStructures_Prime_Log
set_option autoImplicit true
variable {L : Type*} (es : PES L)
open PES
open Configuration
local infixl:50 " ## " => es.minimalConflict
open Log
theorem solution {e : es.Event} : logged es e ↔ ∃ e', e ## e' := by 
  first | exact Iff.rfl | rfl | simp
