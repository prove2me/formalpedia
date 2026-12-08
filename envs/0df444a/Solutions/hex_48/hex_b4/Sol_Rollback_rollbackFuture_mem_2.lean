-- Prove2me | solution 2 for Rollback.rollbackFuture_mem
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T03:50:35.213416+00:00
-- url     : https://prove2.me/submissions/65167b6d-5c81-40ad-82bf-14f7e1c652d4

import Definitions.hex_79.hex_81.Def_EventStructures_Prime_Configuration
import Definitions.hex_ab.hex_7a.Def_EventStructures_Family_Rollback
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Card
import Definitions.hex_82.hex_69.Def_EventStructures_Prime_Rollback
set_option autoImplicit true
variable {L : Type*} (es : PES L)
open Rollback
open Configuration ConfFamily
local infix:50 " ⊢ " => enables es
theorem solution {c : Conf es} {e : es.Event} {x : es.Event} :
    x ∈ (rollbackFuture (es := es) c e).1 ↔ x ∈ c.1 ∧ x ∉ es.future e := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
