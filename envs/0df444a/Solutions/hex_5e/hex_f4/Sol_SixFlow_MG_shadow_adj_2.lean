-- Prove2me | solution 2 for SixFlow.MG.shadow_adj
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T03:46:21.486936+00:00
-- url     : https://prove2.me/submissions/9042671d-b9fb-4fa2-a4b7-47fa2088db85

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
theorem solution {Q : Finset E} {a b : V} :
    (M.shadow Q).Adj a b ↔ (∃ e ∈ Q, s(M.src e, M.tgt e) = s(a, b)) ∧ a ≠ b := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
