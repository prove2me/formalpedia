-- Prove2me | solution 2 for SOA_update_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:29:10.612488+00:00
-- url     : https://prove2.me/submissions/c57ca5ee-4d29-4d7c-bf28-9d1afff53b3c

module
public import Definitions.hex_61.hex_1d.Def_LeanPool_FormalLearningTheory_Criterion_Online
public import Mathlib.Order.Lattice.Nat
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Definitions.hex_d1.hex_ff.Def_LeanPool_FormalLearningTheory_Complexity_GameInfra
set_option autoImplicit true
@[expose] public section
public section
theorem solution (X : Type) (C : ConceptClass X Bool)
    (history : List (X × Bool)) (x : X) (y : Bool) :
    (SOA X C).update history x y = history ++ [(x, y)] := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
