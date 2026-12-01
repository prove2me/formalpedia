-- Prove2me | solution 1 for GreedyUniformity.leaf_z_insert_maximal_of_not_dominates_z
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T19:00:58.992157+00:00
-- url     : https://prove2.me/submissions/21fd0361-4bf8-4da2-ad38-a7283ef47aa9

module
public import Definitions.hex_5d.hex_71.Def_GreedyUniformity_MultiLeaf
public import Definitions.hex_25.hex_87.Def_GreedyUniformity_OneLeaf
public import Theorems.hex_1f.hex_fa.Thm_GreedyUniformity_pendantLeaves_eq_singleton_of_card_eq_one
public import Theorems.hex_2e.hex_2f.Thm_GreedyUniformity_mem_maximalIndependentSetsContaining_iff
public import Theorems.hex_da.hex_ad.Thm_GreedyUniformity_mem_maximalIndependentSetsExcluding_iff
public import Theorems.hex_6a.hex_18.Thm_GreedyUniformity_mem_maximalIndependentSets_iff
public import Theorems.hex_6d.hex_7c.Thm_GreedyUniformity_mem_pendantF_iff
public import Theorems.hex_39.hex_e1.Thm_GreedyUniformity_mem_pendantLeaves_iff
public import Theorems.hex_1b.hex_ba.Thm_GreedyUniformity_pendantLeaves_unique_neighbor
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
    (hcard : (pendantLeaves G y z).card = 1)
    {A : Finset V}
    (hA : IsMaximalIndependentOn G (pendantF G y z) A)
    (hdom : ¬ ∃ a ∈ A, G.Adj a z) :
    IsMaximalIndependent G (insert x (insert z A)) := by
  have hL := pendantLeaves_eq_singleton_of_card_eq_one G hx hcard
  have hIind : IsIndependent G (insert x (insert z A)) := by
    intro a ha b hb hab
    simp only [Finset.mem_insert] at ha hb
    rcases ha with rfl | (rfl | ha)
    · rcases hb with rfl | (rfl | hb)
      · exact G.irrefl hab
      · exact hyz.ne
          (pendantLeaves_unique_neighbor G hleaf hx hab).symm
      · have hby : b = y :=
          pendantLeaves_unique_neighbor G hleaf hx hab
        exact ((mem_pendantF_iff G).1 (hA.1 hb)).2.1 hby
    · rcases hb with rfl | (rfl | hb)
      · exact hyz.ne
          (pendantLeaves_unique_neighbor G hleaf hx (G.adj_symm hab)).symm
      · exact G.irrefl hab
      · exact hdom ⟨b, hb, G.adj_symm hab⟩
    · rcases hb with rfl | (rfl | hb)
      · have hay : a = y :=
          pendantLeaves_unique_neighbor G hleaf hx (G.adj_symm hab)
        exact ((mem_pendantF_iff G).1 (hA.1 ha)).2.1 hay
      · exact hdom ⟨a, ha, hab⟩
      · exact hA.2.1 ha hb hab
  refine ⟨by simp, hIind, ?_⟩
  intro w _ hwI
  by_cases hwy : w = y
  · subst w
    exact ⟨x, by simp, G.adj_symm ((mem_pendantLeaves_iff G).1 hx |>.2)⟩
  have hwz : w ≠ z := by
    intro h
    subst w
    exact hwI (by simp)
  have hwx : w ≠ x := by
    intro h
    subst w
    exact hwI (by simp)
  have hwL : w ∉ pendantLeaves G y z := by
    intro hw
    have : w = x := by
      rw [hL] at hw
      simpa using hw
    exact hwx this
  have hwF : w ∈ pendantF G y z :=
    (mem_pendantF_iff G).2 ⟨hwz, hwy, hwL⟩
  have hwA : w ∉ A := by
    intro hwA
    exact hwI (by simp [hwA])
  rcases hA.2.2 hwF hwA with ⟨a, ha, haw⟩
  exact ⟨a, by simp [ha], haw⟩
end GreedyUniformity
