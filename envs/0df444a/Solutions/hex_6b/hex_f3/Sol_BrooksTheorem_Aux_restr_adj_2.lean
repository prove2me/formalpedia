-- Prove2me | solution 2 for BrooksTheorem.Aux.restr_adj
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T03:42:54.594346+00:00
-- url     : https://prove2.me/submissions/407e1fdc-8332-4cfc-a859-5b47aa774d8d

module
public import Definitions.hex_21.hex_45.Def_BrooksLib_Greedy
public import Definitions.hex_16.hex_a6.Def_BrooksLib_BrooksCore
set_option autoImplicit true
@[expose] public section
public section
open SimpleGraph Finset
open BrooksTheorem
open BrooksTheorem.Aux
variable {V : Type*}
theorem solution {H : SimpleGraph V} {S : Set V} {u v : V} :
    (restr H S).Adj u v ↔ H.Adj u v ∧ u ∈ S ∧ v ∈ S := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
