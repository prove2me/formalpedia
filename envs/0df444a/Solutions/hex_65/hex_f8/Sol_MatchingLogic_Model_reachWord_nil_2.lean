-- Prove2me | solution 2 for MatchingLogic.Model.reachWord_nil
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:23:03.720487+00:00
-- url     : https://prove2.me/submissions/54eee198-f5fa-4a0c-9b90-4b48dbbcc361

module
public import Definitions.hex_7c.hex_f1.Def_LeanPool_MatchingLogic_Semantics
public import Mathlib.Logic.Relation
public import Mathlib.Data.Set.Lattice
public import Mathlib.Data.Set.Lattice
public import Mathlib.Data.Set.Lattice.Image
public import Mathlib.Data.Set.Lattice
public import Mathlib.Data.Set.Lattice
public import Definitions.hex_21.hex_55.Def_LeanPool_MatchingLogic_Boxes
set_option autoImplicit true
@[expose] public section
public section
open MatchingLogic
variable {S : Signature} {Var : Type}
open MatchingLogic.Model
variable (M : Model S)
theorem solution (u v : M.carrier) : M.reachWord [] u v ↔ u = v := by 
  first | rfl | exact bot_le | exact le_top | exact le_rfl | simp
