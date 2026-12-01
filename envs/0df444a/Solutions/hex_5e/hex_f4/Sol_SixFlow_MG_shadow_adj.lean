-- Prove2me | solution 1 for SixFlow.MG.shadow_adj
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T21:57:10.160766+00:00
-- url     : https://prove2.me/submissions/4cfc9b3f-55f4-4195-9640-e309f88f34bc

module
public import Mathlib
public import Definitions.hex_86.hex_00.Def_ThreeFlowLib_SixFlowMG

set_option autoImplicit true
@[expose] public section
public section
open Finset SimpleGraph
attribute [local instance low] Classical.propDecidable
open SixFlow
open SixFlow.MG
variable {V E : Type*} [Fintype V] {A : Type*} [AddCommGroup A] (M : MG V E)
variable {M}
namespace SixFlow.MG
theorem _root_.solution {Q : Finset E} {a b : V} :
    (M.shadow Q).Adj a b ↔ (∃ e ∈ Q, s(M.src e, M.tgt e) = s(a, b)) ∧ a ≠ b := by
  simp [shadow, fromEdgeSet_adj]
end SixFlow.MG
