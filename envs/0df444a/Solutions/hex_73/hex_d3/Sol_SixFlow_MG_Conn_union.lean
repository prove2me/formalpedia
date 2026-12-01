-- Prove2me | solution 1 for SixFlow.MG.Conn.union
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T21:58:52.414622+00:00
-- url     : https://prove2.me/submissions/ecae193c-6c38-4d33-96ed-9e6de3e736e4

module
public import Mathlib
public import Definitions.hex_86.hex_00.Def_ThreeFlowLib_SixFlowMG
public import Theorems.hex_0b.hex_16.Thm_SixFlow_MG_ins_mono
public import Theorems.hex_65.hex_5f.Thm_SixFlow_MG_shadow_mono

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
namespace Conn
theorem _root_.solution {Q Q' : Finset E} {W W' : Finset V} (h : M.Conn Q W) (h' : M.Conn Q' W')
    {c : V} (hc : c ∈ W) (hc' : c ∈ W') : M.Conn (Q ∪ Q') (W ∪ W') := by
  refine ⟨union_subset (h.1.trans (ins_mono subset_union_left))
    (h'.1.trans (ins_mono subset_union_right)), ?_⟩
  have key : ∀ a ∈ W ∪ W', (M.shadow (Q ∪ Q')).Reachable a c := by
    intro a ha
    rcases mem_union.mp ha with ha | ha
    · exact (h.2 a ha c hc).mono (shadow_mono subset_union_left)
    · exact (h'.2 a ha c hc').mono (shadow_mono subset_union_right)
  intro a ha b hb
  exact (key a ha).trans (key b hb).symm
end Conn
end SixFlow.MG
