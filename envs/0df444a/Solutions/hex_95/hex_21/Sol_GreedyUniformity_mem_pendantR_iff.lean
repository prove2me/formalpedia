-- Prove2me | solution 1 for GreedyUniformity.mem_pendantR_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T18:57:07.711129+00:00
-- url     : https://prove2.me/submissions/81c00f9b-ccaa-4239-9d9a-76fb1f1abefa

module
public import Definitions.hex_0e.hex_61.Def_GreedyUniformity_Counting
public import Definitions.hex_20.hex_f9.Def_GreedyUniformity_Pendant
public import Theorems.hex_2e.hex_2f.Thm_GreedyUniformity_mem_maximalIndependentSetsContaining_iff
public import Theorems.hex_da.hex_ad.Thm_GreedyUniformity_mem_maximalIndependentSetsExcluding_iff
public import Theorems.hex_6a.hex_18.Thm_GreedyUniformity_mem_maximalIndependentSets_iff
attribute [local simp] GreedyUniformity.mem_maximalIndependentSets_iff


attribute [local simp] GreedyUniformity.mem_maximalIndependentSetsContaining_iff
attribute [local simp] GreedyUniformity.mem_maximalIndependentSetsExcluding_iff

set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
namespace GreedyUniformity
theorem _root_.solution {y z w : V} :
    w ∈ pendantR G y z ↔ w ≠ y ∧ w ∉ pendantLeaves G y z := by
  simp [pendantR, and_left_comm, and_assoc]
end GreedyUniformity
