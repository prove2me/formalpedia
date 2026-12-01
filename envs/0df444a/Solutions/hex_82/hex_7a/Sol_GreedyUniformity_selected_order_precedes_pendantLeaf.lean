-- Prove2me | solution 1 for GreedyUniformity.selected_order_precedes_pendantLeaf
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T19:00:08.619194+00:00
-- url     : https://prove2.me/submissions/7e015b7d-a98c-4913-b04a-e69d8bbf3faf

module
public import Definitions.hex_08.hex_0c.Def_GreedyUniformity_Marginal
public import Definitions.hex_4e.hex_c4.Def_GreedyUniformity_OrderCount
public import Definitions.hex_5d.hex_71.Def_GreedyUniformity_MultiLeaf
public import Theorems.hex_cd.hex_48.Thm_GreedyUniformity_degree_one_adj_unique
public import Theorems.hex_2c.hex_2f.Thm_GreedyUniformity_greedyOutput_maximal
public import Theorems.hex_fe.hex_65.Thm_GreedyUniformity_greedyOutput_priorityCertificate
public import Theorems.hex_2e.hex_2f.Thm_GreedyUniformity_mem_maximalIndependentSetsContaining_iff
public import Theorems.hex_da.hex_ad.Thm_GreedyUniformity_mem_maximalIndependentSetsExcluding_iff
public import Theorems.hex_6a.hex_18.Thm_GreedyUniformity_mem_maximalIndependentSets_iff
public import Theorems.hex_39.hex_e1.Thm_GreedyUniformity_mem_pendantLeaves_iff
public import Theorems.hex_a7.hex_b9.Thm_GreedyUniformity_pendantLeaves_degree_one
attribute [local simp] GreedyUniformity.mem_maximalIndependentSetsContaining_iff
attribute [local simp] GreedyUniformity.mem_maximalIndependentSetsExcluding_iff
attribute [local simp] GreedyUniformity.mem_maximalIndependentSets_iff



set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
namespace GreedyUniformity
theorem _root_.solution
    {y z x : V}
    (hleaf : ∀ q : V, G.Adj y q → q ≠ z → G.degree q = 1)
    (hx : x ∈ pendantLeaves G y z)
    {l : List V} (hl : IsVertexOrder l)
    (hyout : y ∈ greedyOutput G l) :
    Precedes l y x := by
  have hmax := greedyOutput_maximal G hl
  have hxout : x ∉ greedyOutput G l := by
    intro hxout
    exact hmax.2.1 hyout hxout ((mem_pendantLeaves_iff G).1 hx |>.2)
  have hcert := greedyOutput_priorityCertificate G hl
  rcases hcert.2.2 hxout with ⟨u, hu, hux, hprec⟩
  have huy : u = y := by
    apply degree_one_adj_unique G (pendantLeaves_degree_one G hleaf hx)
    · exact G.adj_symm ((mem_pendantLeaves_iff G).1 hx |>.2)
    · exact G.adj_symm hux
  simpa [huy] using hprec
end GreedyUniformity
