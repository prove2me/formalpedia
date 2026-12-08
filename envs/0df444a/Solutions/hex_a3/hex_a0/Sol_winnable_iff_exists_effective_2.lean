-- Prove2me | solution 2 for winnable_iff_exists_effective
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T23:51:44.669978+00:00
-- url     : https://prove2.me/submissions/6e7ca518-a142-4ed2-8a23-f3b340d637a1

module
public import Definitions.hex_50.hex_b9.Def_ChipFiringWithLean_Basic
public import Definitions.hex_90.hex_31.Def_ChipFiringWithLean_Rank
set_option autoImplicit true
@[expose] public section
public section
set_option trace.split.failure true
open Multiset Finset
theorem solution (G : CFGraph) (D : CFDiv G) :
  winnable G D ↔ ∃ D' : CFDiv G, effective D' ∧ linear_equiv G D D' := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
