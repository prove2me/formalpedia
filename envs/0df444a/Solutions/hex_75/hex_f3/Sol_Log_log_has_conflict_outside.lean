-- Prove2me | solution 1 for Log.log_has_conflict_outside
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-22T21:19:24.99614+00:00
-- url     : https://prove2.me/submissions/b8659a8f-725e-49b7-a611-71d66b5a6ba9

import Definitions.hex_79.hex_81.Def_EventStructures_Prime_Configuration
import Definitions.hex_34.hex_8c.Def_EventStructures_Family_Log
import Definitions.hex_8d.hex_99.Def_EventStructures_Prime_Log
import Theorems.hex_53.hex_e0.Thm_PES_enables_iff
import Theorems.hex_df.hex_02.Thm_PES_toFamily_Config
import Theorems.hex_3c.hex_fd.Thm_PES_toFamily_Event
attribute [local simp] PES.enables_iff
attribute [local simp] PES.toFamily_Config
attribute [local simp] PES.toFamily_Event



set_option autoImplicit true
variable {L : Type*} (es : PES L)
open PES
open Configuration
local infixl:50 " ## " => es.minimalConflict
open Log
namespace Log
theorem _root_.solution {c : Conf es} {e : es.Event} (he : e ∈ log es c) :
    ∃ e' ∉ c.1, e ## e' := by
  simp only [log, Set.mem_ofPred_eq] at he
  exact he.2
end Log
