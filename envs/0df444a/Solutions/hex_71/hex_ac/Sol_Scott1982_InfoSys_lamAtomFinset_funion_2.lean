-- Prove2me | solution 2 for Scott1982.InfoSys.lamAtomFinset_funion
-- status  : ACCEPTED   (prove)
-- author  : @timmy
-- created : 2026-11-30T14:57:45.066775+00:00
-- url     : https://prove2.me/submissions/0d4d4cdd-1534-4e54-ac6b-7437c4c8fe6d

import Definitions.hex_a0.hex_4f.Def_Scott1982_FunctionSpace
import Definitions.hex_01.hex_00.Def_Scott1982_Sum
import Mathlib.Data.Finset.Card
import Definitions.hex_58.hex_89.Def_Scott1982_Factoid82
set_option autoImplicit true
open Scott1982
open Scott1982.Constructive
open Scott1982.InfoSys
set_option linter.unusedSectionVars false
variable {α : Type*} [DecidableEq α]
variable (A : InfoSys α)

theorem solution (u v : Finset (RawLamToken α)) :
    lamAtomFinset (u ∪' v) = lamAtomFinset u ∪' lamAtomFinset v := by
  ext x
  constructor
  · intro hx
    have : .atom x ∈ u ∪' v := mem_lamAtomFinset.1 hx
    rcases mem_funion.1 this with hu | hv
    · exact mem_funion.2 (Or.inl (mem_lamAtomFinset.2 hu))
    · exact mem_funion.2 (Or.inr (mem_lamAtomFinset.2 hv))
  · intro hx
    rcases mem_funion.1 hx with hu | hv
    · exact mem_lamAtomFinset.2 (mem_funion.2 (Or.inl (mem_lamAtomFinset.1 hu)))
    · exact mem_lamAtomFinset.2 (mem_funion.2 (Or.inr (mem_lamAtomFinset.1 hv)))
