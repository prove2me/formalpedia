-- Prove2me | solution 1 for GreedyUniformity.not_uniformFibres_of_one_pendantLeaf
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T19:03:55.939966+00:00
-- url     : https://prove2.me/submissions/f4a3e54f-28a0-4d38-8474-ecffe9c7c830

module
public import Definitions.hex_5d.hex_71.Def_GreedyUniformity_MultiLeaf
public import Definitions.hex_25.hex_87.Def_GreedyUniformity_OneLeaf
public import Theorems.hex_bd.hex_62.Thm_GreedyUniformity_center_insert_maximal_of_maximalOn_pendantF
public import Theorems.hex_0c.hex_80.Thm_GreedyUniformity_leaf_insert_maximal_of_dominates_z
public import Theorems.hex_9e.hex_6f.Thm_GreedyUniformity_leaf_z_insert_maximal_of_not_dominates_z
public import Theorems.hex_f4.hex_81.Thm_GreedyUniformity_fibreCount_leaf_lt_center_of_dominates_z
public import Theorems.hex_43.hex_6a.Thm_GreedyUniformity_fibreCount_center_lt_leaf_z_of_not_dominates_z
public import Theorems.hex_2e.hex_2f.Thm_GreedyUniformity_mem_maximalIndependentSetsContaining_iff
public import Theorems.hex_da.hex_ad.Thm_GreedyUniformity_mem_maximalIndependentSetsExcluding_iff
public import Theorems.hex_6a.hex_18.Thm_GreedyUniformity_mem_maximalIndependentSets_iff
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
    {y z x : V} (hyz : G.Adj y z)
    (hleaf : ∀ q : V, G.Adj y q → q ≠ z → G.degree q = 1)
    (hx : x ∈ pendantLeaves G y z)
    (hcard : (pendantLeaves G y z).card = 1) :
    ¬ UniformFibres G := by
  classical
  have hemptySub : (∅ : Finset V) ⊆ pendantF G y z := by simp
  have hemptyInd : IsIndependent G (∅ : Finset V) := by
    intro a ha
    simp at ha
  obtain ⟨A, hA, _⟩ :=
    exists_maximalIndependentOn_superset
      G hemptySub hemptyInd
  have hIy : IsMaximalIndependent G (insert y A) :=
    center_insert_maximal_of_maximalOn_pendantF G hyz hA
  by_cases hdom : ∃ a ∈ A, G.Adj a z
  · have hIx : IsMaximalIndependent G (insert x A) :=
      leaf_insert_maximal_of_dominates_z
        G hyz hleaf hx hcard hA hdom
    have hlt :=
      fibreCount_leaf_lt_center_of_dominates_z
        G hyz hleaf hx hA hdom
    intro hU
    have heq := hU hIx hIy
    omega
  · have hIx : IsMaximalIndependent G (insert x (insert z A)) :=
      leaf_z_insert_maximal_of_not_dominates_z
        G hyz hleaf hx hcard hA hdom
    have hlt :=
      fibreCount_center_lt_leaf_z_of_not_dominates_z
        G hyz hleaf hx hcard hA hdom
    intro hU
    have heq := hU hIy hIx
    omega
end GreedyUniformity
