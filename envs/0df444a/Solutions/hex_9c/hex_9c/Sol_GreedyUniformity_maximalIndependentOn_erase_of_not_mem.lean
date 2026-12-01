-- Prove2me | solution 1 for GreedyUniformity.maximalIndependentOn_erase_of_not_mem
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T18:55:07.332289+00:00
-- url     : https://prove2.me/submissions/666936b6-39fc-40bf-ac2b-c85b5d42ec90

module
public import Definitions.hex_44.hex_2d.Def_GreedyUniformity_Bridge
public import Definitions.hex_0e.hex_61.Def_GreedyUniformity_Counting

set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]
namespace GreedyUniformity
theorem _root_.solution (G : SimpleGraph V)
    {S I : Finset V} {z : V}
    (hI : IsMaximalIndependentOn G S I) (hz : z ∉ I) :
    IsMaximalIndependentOn G (S.erase z) I := by
  refine ⟨?_, hI.2.1, ?_⟩
  · intro x hx
    exact Finset.mem_erase.mpr ⟨fun hxz => hz (hxz ▸ hx), hI.1 hx⟩
  · intro w hw hwI
    exact hI.2.2 (Finset.mem_of_mem_erase hw) hwI
end GreedyUniformity
