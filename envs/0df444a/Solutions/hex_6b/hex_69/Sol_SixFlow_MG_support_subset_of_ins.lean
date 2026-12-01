-- Prove2me | solution 1 for SixFlow.MG.support_subset_of_ins
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:01:13.628807+00:00
-- url     : https://prove2.me/submissions/4f139259-ecd4-4ef3-aef8-d1bb51413913

module
public import Mathlib
public import Definitions.hex_86.hex_00.Def_ThreeFlowLib_SixFlowMG
public import Theorems.hex_e6.hex_e1.Thm_SixFlow_MG_mem_of_reachable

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
theorem _root_.solution {Q : Finset E} {T : Finset V} (hQ : Q ⊆ M.ins T) {a b : V}
    (ha : a ∈ T) (p : (M.shadow Q).Walk a b) : ∀ v ∈ p.support, v ∈ T := by
  intro v hv
  exact mem_of_reachable hQ ha ⟨p.takeUntil v hv⟩
end SixFlow.MG
