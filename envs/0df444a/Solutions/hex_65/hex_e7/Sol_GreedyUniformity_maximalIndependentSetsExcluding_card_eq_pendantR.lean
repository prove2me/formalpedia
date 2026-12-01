-- Prove2me | solution 1 for GreedyUniformity.maximalIndependentSetsExcluding_card_eq_pendantR
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T19:02:01.68963+00:00
-- url     : https://prove2.me/submissions/f0c4aa91-cf61-41ad-9c66-1fae0c6e64f5

module
public import Definitions.hex_0e.hex_61.Def_GreedyUniformity_Counting
public import Definitions.hex_20.hex_f9.Def_GreedyUniformity_Pendant
public import Theorems.hex_2e.hex_2f.Thm_GreedyUniformity_mem_maximalIndependentSetsContaining_iff
public import Theorems.hex_da.hex_ad.Thm_GreedyUniformity_mem_maximalIndependentSetsExcluding_iff
public import Theorems.hex_39.hex_e1.Thm_GreedyUniformity_mem_pendantLeaves_iff
public import Theorems.hex_95.hex_21.Thm_GreedyUniformity_mem_pendantR_iff
public import Theorems.hex_1b.hex_ba.Thm_GreedyUniformity_pendantLeaves_unique_neighbor
public import Theorems.hex_30.hex_d9.Thm_GreedyUniformity_leaf_forced_into_maximal_of_center_absent
public import Theorems.hex_dc.hex_b1.Thm_GreedyUniformity_isIndependent_mono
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
    (maximalIndependentSetsExcluding G y).card =
      (maximalIndependentSetsOn G (pendantR G y z)).card := by
  classical
  apply Finset.card_bij (fun I _ => I \ pendantLeaves G y z)
  · intro I hI
    have hIM := (mem_maximalIndependentSetsExcluding_iff G).1 hI
    apply (mem_maximalIndependentSetsOn_iff G).2
    refine ⟨?_, isIndependent_mono G hIM.1.2.1 (Finset.sdiff_subset), ?_⟩
    · intro a ha
      have haI : a ∈ I := (Finset.mem_sdiff.mp ha).1
      have haL : a ∉ pendantLeaves G y z := (Finset.mem_sdiff.mp ha).2
      exact (mem_pendantR_iff G).2
        ⟨fun hay => hIM.2 (hay ▸ haI), haL⟩
    · intro w hwR hwB
      have hwL : w ∉ pendantLeaves G y z := (mem_pendantR_iff G).1 hwR |>.2
      have hwI : w ∉ I := by
        intro hwI
        exact hwB (Finset.mem_sdiff.mpr ⟨hwI, hwL⟩)
      rcases hIM.1.2.2 (by simp) hwI with ⟨a, haI, haw⟩
      have haL : a ∉ pendantLeaves G y z := by
        intro haL
        have hay : w = y :=
          pendantLeaves_unique_neighbor G hleaf haL haw
        exact (mem_pendantR_iff G).1 hwR |>.1 hay
      exact ⟨a, Finset.mem_sdiff.mpr ⟨haI, haL⟩, haw⟩
  · intro I hI J hJ hEq
    have hIM := (mem_maximalIndependentSetsExcluding_iff G).1 hI
    have hJM := (mem_maximalIndependentSetsExcluding_iff G).1 hJ
    have hLI : pendantLeaves G y z ⊆ I := by
      intro l hl
      exact leaf_forced_into_maximal_of_center_absent G hleaf hIM.1 hIM.2 hl
    have hLJ : pendantLeaves G y z ⊆ J := by
      intro l hl
      exact leaf_forced_into_maximal_of_center_absent G hleaf hJM.1 hJM.2 hl
    apply Finset.Subset.antisymm
    · intro a ha
      by_cases haL : a ∈ pendantLeaves G y z
      · exact hLJ haL
      · have haB : a ∈ I \ pendantLeaves G y z :=
          Finset.mem_sdiff.mpr ⟨ha, haL⟩
        have : a ∈ J \ pendantLeaves G y z := hEq ▸ haB
        exact (Finset.mem_sdiff.mp this).1
    · intro a ha
      by_cases haL : a ∈ pendantLeaves G y z
      · exact hLI haL
      · have haB : a ∈ J \ pendantLeaves G y z :=
          Finset.mem_sdiff.mpr ⟨ha, haL⟩
        have : a ∈ I \ pendantLeaves G y z := hEq.symm ▸ haB
        exact (Finset.mem_sdiff.mp this).1
  · intro B hB
    have hBM : IsMaximalIndependentOn G (pendantR G y z) B :=
      (mem_maximalIndependentSetsOn_iff G).1 hB
    let L := pendantLeaves G y z
    let I : Finset V := L ∪ B
    have hIind : IsIndependent G I := by
      intro a ha b hb hab
      simp only [I, Finset.mem_union] at ha hb
      rcases ha with haL | haB
      · rcases hb with hbL | hbB
        · have hby : b = y :=
            pendantLeaves_unique_neighbor G hleaf haL hab
          have : y ∉ L := by
            simp [L, pendantLeaves, SimpleGraph.mem_neighborFinset]
          exact this (hby ▸ hbL)
        · have hby : b = y :=
            pendantLeaves_unique_neighbor G hleaf haL hab
          have hbR := hBM.1 hbB
          exact ((mem_pendantR_iff G).1 hbR).1 hby
      · rcases hb with hbL | hbB
        · have hay : a = y :=
            pendantLeaves_unique_neighbor G hleaf hbL (G.adj_symm hab)
          have haR := hBM.1 haB
          exact ((mem_pendantR_iff G).1 haR).1 hay
        · exact hBM.2.1 haB hbB hab
    have hIM : IsMaximalIndependent G I := by
      refine ⟨by simp, hIind, ?_⟩
      intro w _ hwI
      by_cases hwy : w = y
      · subst w
        rcases hL with ⟨l, hl⟩
        exact ⟨l, by simp [I, L, hl],
          G.adj_symm ((mem_pendantLeaves_iff G).1 hl |>.2)⟩
      · have hwL : w ∉ L := by
          intro hwL
          exact hwI (by simp [I, hwL])
        have hwR : w ∈ pendantR G y z :=
          (mem_pendantR_iff G).2 ⟨hwy, by simpa [L] using hwL⟩
        have hwB : w ∉ B := by
          intro hwB
          exact hwI (by simp [I, hwB])
        rcases hBM.2.2 hwR hwB with ⟨a, haB, haw⟩
        exact ⟨a, by simp [I, haB], haw⟩
    have hyI : y ∉ I := by
      intro hy
      rcases Finset.mem_union.mp hy with hyL | hyB
      · have : y ∉ L := by
          simp [L, pendantLeaves, SimpleGraph.mem_neighborFinset]
        exact this hyL
      · exact ((mem_pendantR_iff G).1 (hBM.1 hyB)).1 rfl
    refine ⟨I, (mem_maximalIndependentSetsExcluding_iff G).2 ⟨hIM, hyI⟩, ?_⟩
    ext a
    simp only [I, L, Finset.mem_sdiff, Finset.mem_union]
    constructor
    · rintro ⟨haL | haB, hnotL⟩
      · exact (hnotL haL).elim
      · exact haB
    · intro haB
      refine ⟨Or.inr haB, ?_⟩
      intro haL
      have haR := hBM.1 haB
      exact ((mem_pendantR_iff G).1 haR).2 haL
end GreedyUniformity
