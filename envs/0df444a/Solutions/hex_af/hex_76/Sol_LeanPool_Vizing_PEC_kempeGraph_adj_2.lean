-- Prove2me | solution 2 for LeanPool.Vizing.PEC.kempeGraph_adj
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:50:10.263481+00:00
-- url     : https://prove2.me/submissions/e4deb72a-dfc3-403b-974c-ba1e3235292b

module
public import Definitions.hex_5e.hex_e9.Def_LeanPool_Vizing_Endpoints
public import Definitions.hex_ce.hex_1c.Def_LeanPool_Vizing_Kempe
set_option autoImplicit true
@[expose] public section
public section
open SimpleGraph Finset
open LeanPool LeanPool.Vizing
open LeanPool.Vizing.PEC
variable {V : Type*} [Fintype V] [DecidableEq V] {C : Type*} [DecidableEq C]
  {G : SimpleGraph V}
omit [Fintype V] [DecidableEq V] [DecidableEq C]
theorem solution {c : PEC G C} {a b : C} {u v : V} :
    (c.kempeGraph a b).Adj u v ↔ u ≠ v ∧ (c.col u v = some a ∨ c.col u v = some b) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
