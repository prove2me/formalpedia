-- Prove2me | solution 1 for GreedyUniformity.maximalIndependentSetsExcluding_card_le_two_mul_containing
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T19:03:00.544739+00:00
-- url     : https://prove2.me/submissions/1ac63ac5-7c4f-41a6-b6bf-f2abbe800b7e

module
public import Definitions.hex_0e.hex_61.Def_GreedyUniformity_Counting
public import Definitions.hex_20.hex_f9.Def_GreedyUniformity_Pendant
public import Theorems.hex_2e.hex_2f.Thm_GreedyUniformity_mem_maximalIndependentSetsContaining_iff
public import Theorems.hex_da.hex_ad.Thm_GreedyUniformity_mem_maximalIndependentSetsExcluding_iff
public import Theorems.hex_a7.hex_4d.Thm_GreedyUniformity_maximalIndependentSetsContaining_card_eq_pendantF
public import Theorems.hex_65.hex_e7.Thm_GreedyUniformity_maximalIndependentSetsExcluding_card_eq_pendantR
public import Theorems.hex_14.hex_7a.Thm_GreedyUniformity_maximalIndependentSetsOn_card_le_two_mul_erase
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
theorem _root_.solution
    {y z : V} (hyz : G.Adj y z)
    (hleaf : ∀ q : V, G.Adj y q → q ≠ z → G.degree q = 1)
    (hL : (pendantLeaves G y z).Nonempty) :
    (maximalIndependentSetsExcluding G y).card ≤
      2 * (maximalIndependentSetsContaining G y).card := by
  rw [maximalIndependentSetsExcluding_card_eq_pendantR G hyz hleaf hL,
    maximalIndependentSetsContaining_card_eq_pendantF G hyz]
  simpa [pendantF] using
    maximalIndependentSetsOn_card_le_two_mul_erase
      G (pendantR G y z) z
end GreedyUniformity
