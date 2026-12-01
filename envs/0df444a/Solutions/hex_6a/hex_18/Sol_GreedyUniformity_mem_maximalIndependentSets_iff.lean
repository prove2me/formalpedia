-- Prove2me | solution 1 for GreedyUniformity.mem_maximalIndependentSets_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T18:50:13.415247+00:00
-- url     : https://prove2.me/submissions/ae540c9a-e378-4dcc-855c-e4c1991c5e57

module
public import Definitions.hex_9d.hex_7a.Def_GreedyUniformity_Basic
public import Definitions.hex_44.hex_2d.Def_GreedyUniformity_Bridge

set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]
namespace GreedyUniformity
theorem _root_.solution (G : SimpleGraph V)
    {I : Finset V} :
    I ∈ maximalIndependentSets G ↔ IsMaximalIndependent G I := by
  classical
  simp [maximalIndependentSets]
end GreedyUniformity
