-- Prove2me | solution 2 for Path.execList_to_path_trace
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:18:23.841855+00:00
-- url     : https://prove2.me/submissions/99bc6852-6594-4e72-a22c-10f63539e3ed

import Definitions.hex_1a.hex_c7.Def_EventStructures_Family_Basic
import Definitions.hex_3c.hex_5f.Def_EventStructures_Family_Trace
import Mathlib.CategoryTheory.Category.Basic
import Mathlib.Data.Setoid.Basic
import Mathlib.Data.Nat.Find
import Definitions.hex_a9.hex_a8.Def_EventStructures_Family_Path
set_option autoImplicit true
variable {L : Type*} (F : ConfFamily L)
open ConfFamily
local infix:50 " ⊢ " => enables F
open Path
theorem solution {c₁ c₂ : Conf F} {t : List F.Event}
    (h : ExecList F c₁ t c₂) :
    trace F (execList_to_path (F := F) h) = t := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
