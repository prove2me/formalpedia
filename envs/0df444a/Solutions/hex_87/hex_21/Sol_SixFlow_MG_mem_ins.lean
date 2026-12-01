-- Prove2me | solution 1 for SixFlow.MG.mem_ins
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T21:57:09.588625+00:00
-- url     : https://prove2.me/submissions/ce1bd66d-b7ad-4188-b18c-dabd9b3112fb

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
theorem _root_.solution {T : Finset V} {e : E} : e ∈ M.ins T ↔ e ∈ M.act ∧ M.src e ∈ T ∧ M.tgt e ∈ T := by
  simp [ins]
end SixFlow.MG
