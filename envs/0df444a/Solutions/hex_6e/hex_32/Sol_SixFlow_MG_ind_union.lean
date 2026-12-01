-- Prove2me | solution 1 for SixFlow.MG.ind_union
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T21:57:16.609064+00:00
-- url     : https://prove2.me/submissions/a4bad9e5-d01c-48ed-ab44-c9b102204813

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
theorem _root_.solution {F G : Finset E} (h : Disjoint F G) (a : A) :
    ind (F ∪ G) a = ind F a + ind G a := by
  funext e
  simp only [ind, Pi.add_apply, mem_union]
  by_cases hF : e ∈ F
  · have hG : e ∉ G := disjoint_left.mp h hF
    simp [hF, hG]
  · simp [hF]
end SixFlow.MG
