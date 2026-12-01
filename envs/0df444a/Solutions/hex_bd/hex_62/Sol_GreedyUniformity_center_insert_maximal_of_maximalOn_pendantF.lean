-- Prove2me | solution 1 for GreedyUniformity.center_insert_maximal_of_maximalOn_pendantF
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T18:59:54.727453+00:00
-- url     : https://prove2.me/submissions/014952ed-8c6f-47e3-929e-c394455825e6

module
public import Definitions.hex_5d.hex_71.Def_GreedyUniformity_MultiLeaf
public import Definitions.hex_25.hex_87.Def_GreedyUniformity_OneLeaf
public import Theorems.hex_2e.hex_2f.Thm_GreedyUniformity_mem_maximalIndependentSetsContaining_iff
public import Theorems.hex_da.hex_ad.Thm_GreedyUniformity_mem_maximalIndependentSetsExcluding_iff
public import Theorems.hex_6a.hex_18.Thm_GreedyUniformity_mem_maximalIndependentSets_iff
public import Theorems.hex_6d.hex_7c.Thm_GreedyUniformity_mem_pendantF_iff
public import Theorems.hex_39.hex_e1.Thm_GreedyUniformity_mem_pendantLeaves_iff
public import Theorems.hex_dc.hex_a4.Thm_GreedyUniformity_pendantF_not_adj_center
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
    {y z : V} (hyz : G.Adj y z) {A : Finset V}
    (hA : IsMaximalIndependentOn G (pendantF G y z) A) :
    IsMaximalIndependent G (insert y A) := by
  have hIind : IsIndependent G (insert y A) := by
    intro a ha b hb hab
    simp only [Finset.mem_insert] at ha hb
    rcases ha with rfl | ha
    · rcases hb with rfl | hb
      · exact G.irrefl hab
      · exact pendantF_not_adj_center G (hA.1 hb) hab
    · rcases hb with rfl | hb
      · exact pendantF_not_adj_center G (hA.1 ha) (G.adj_symm hab)
      · exact hA.2.1 ha hb hab
  refine ⟨by simp, hIind, ?_⟩
  intro w _ hwI
  by_cases hwy : G.Adj y w
  · exact ⟨y, by simp, hwy⟩
  · have hwyne : w ≠ y := by
      intro h
      subst w
      exact hwI (by simp)
    have hwz : w ≠ z := by
      intro h
      subst w
      exact hwy hyz
    have hwL : w ∉ pendantLeaves G y z := by
      intro hwL
      exact hwy ((mem_pendantLeaves_iff G).1 hwL |>.2)
    have hwF : w ∈ pendantF G y z :=
      (mem_pendantF_iff G).2 ⟨hwz, hwyne, hwL⟩
    have hwA : w ∉ A := by
      intro hwA
      exact hwI (by simp [hwA])
    rcases hA.2.2 hwF hwA with ⟨a, haA, haw⟩
    exact ⟨a, by simp [haA], haw⟩
end GreedyUniformity
