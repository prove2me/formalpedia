-- Prove2me | solution 1 for GreedyUniformity.pendantLeaves_degree_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T18:58:59.942239+00:00
-- url     : https://prove2.me/submissions/41d119d6-bee6-47f0-98ec-b1f10f6806ec

module
public import Definitions.hex_0e.hex_61.Def_GreedyUniformity_Counting
public import Definitions.hex_20.hex_f9.Def_GreedyUniformity_Pendant
public import Theorems.hex_39.hex_e1.Thm_GreedyUniformity_mem_pendantLeaves_iff

set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
namespace GreedyUniformity
theorem _root_.solution {y z w : V}
    (hleaf : ∀ q : V, G.Adj y q → q ≠ z → G.degree q = 1)
    (hw : w ∈ pendantLeaves G y z) :
    G.degree w = 1 := by
  exact hleaf w ((mem_pendantLeaves_iff G).1 hw).2
    ((mem_pendantLeaves_iff G).1 hw).1
end GreedyUniformity
