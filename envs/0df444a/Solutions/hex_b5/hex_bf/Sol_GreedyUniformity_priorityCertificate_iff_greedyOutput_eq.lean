-- Prove2me | solution 1 for GreedyUniformity.priorityCertificate_iff_greedyOutput_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T18:57:48.773023+00:00
-- url     : https://prove2.me/submissions/502b29c9-3c88-4a76-bcea-a3c9a6bc9ce1

module
public import Definitions.hex_9d.hex_7a.Def_GreedyUniformity_Basic
public import Definitions.hex_44.hex_2d.Def_GreedyUniformity_Bridge
public import Theorems.hex_fe.hex_65.Thm_GreedyUniformity_greedyOutput_priorityCertificate
public import Theorems.hex_e8.hex_61.Thm_GreedyUniformity_greedyOutput_eq_of_priorityCertificate

set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]
namespace GreedyUniformity
theorem _root_.solution (G : SimpleGraph V)
    {I : Finset V} {l : List V} (hl : IsVertexOrder l) :
    PriorityCertificate G I l ↔ greedyOutput G l = I := by
  constructor
  · exact greedyOutput_eq_of_priorityCertificate G
  · intro hout
    simpa [hout] using greedyOutput_priorityCertificate G hl
end GreedyUniformity
