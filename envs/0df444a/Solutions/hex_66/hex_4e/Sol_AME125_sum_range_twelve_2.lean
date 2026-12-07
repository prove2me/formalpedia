-- Prove2me | solution 2 for AME125.sum_range_twelve
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:51:40.892114+00:00
-- url     : https://prove2.me/submissions/36d64d60-4646-4063-ba08-c15ab19efa27

module
public import Definitions.hex_e9.hex_03.Def_AME125_Data
public import Definitions.hex_e6.hex_88.Def_AME125_GraphState
public import Definitions.hex_a7.hex_2b.Def_AME125_Certificate
set_option autoImplicit false
@[expose] public section
public section
open AME125
open scoped Matrix
theorem solution {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    ((List.range 12).map f).sum = ∑ j : Fin 12, f j := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
