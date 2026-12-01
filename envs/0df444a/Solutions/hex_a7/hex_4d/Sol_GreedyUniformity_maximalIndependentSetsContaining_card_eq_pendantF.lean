-- Prove2me | solution 1 for GreedyUniformity.maximalIndependentSetsContaining_card_eq_pendantF
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T19:00:00.48686+00:00
-- url     : https://prove2.me/submissions/db7dd03c-5f1a-4bc4-80e6-8a4f50681bfa

module
public import Definitions.hex_0e.hex_61.Def_GreedyUniformity_Counting
public import Definitions.hex_20.hex_f9.Def_GreedyUniformity_Pendant
public import Theorems.hex_2e.hex_2f.Thm_GreedyUniformity_mem_maximalIndependentSetsContaining_iff
public import Theorems.hex_da.hex_ad.Thm_GreedyUniformity_mem_maximalIndependentSetsExcluding_iff
public import Theorems.hex_39.hex_e1.Thm_GreedyUniformity_mem_pendantLeaves_iff
public import Theorems.hex_6d.hex_7c.Thm_GreedyUniformity_mem_pendantF_iff
public import Theorems.hex_dc.hex_a4.Thm_GreedyUniformity_pendantF_not_adj_center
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
    {y z : V} (hyz : G.Adj y z) :
    (maximalIndependentSetsContaining G y).card =
      (maximalIndependentSetsOn G (pendantF G y z)).card := by
  classical
  apply Finset.card_bij (fun I _ => I.erase y)
  · intro I hI
    have hIM := (mem_maximalIndependentSetsContaining_iff G).1 hI
    apply (mem_maximalIndependentSetsOn_iff G).2
    refine ⟨?_, isIndependent_mono G hIM.1.2.1 (Finset.erase_subset y I), ?_⟩
    · intro a ha
      have hae := Finset.mem_erase.mp ha
      apply (mem_pendantF_iff G).2
      refine ⟨?_, hae.1, ?_⟩
      · intro haz
        subst a
        exact hIM.1.2.1 hIM.2 hae.2 hyz
      · intro haL
        have haya : G.Adj y a := (mem_pendantLeaves_iff G).1 haL |>.2
        exact hIM.1.2.1 hIM.2 hae.2 haya
    · intro w hwF hwE
      have hwy : w ≠ y := (mem_pendantF_iff G).1 hwF |>.2.1
      have hwI : w ∉ I := by
        intro hw
        exact hwE (Finset.mem_erase.mpr ⟨hwy, hw⟩)
      rcases hIM.1.2.2 (by simp) hwI with ⟨a, haI, haw⟩
      have hay : a ≠ y := by
        intro hay
        subst a
        exact pendantF_not_adj_center G hwF haw
      exact ⟨a, Finset.mem_erase.mpr ⟨hay, haI⟩, haw⟩
  · intro I hI J hJ hEq
    have hi := (mem_maximalIndependentSetsContaining_iff G).1 hI |>.2
    have hj := (mem_maximalIndependentSetsContaining_iff G).1 hJ |>.2
    calc
      I = insert y (I.erase y) := (Finset.insert_erase hi).symm
      _ = insert y (J.erase y) := congrArg (insert y) hEq
      _ = J := Finset.insert_erase hj
  · intro A hA
    have hAM : IsMaximalIndependentOn G (pendantF G y z) A :=
      (mem_maximalIndependentSetsOn_iff G).1 hA
    let I : Finset V := insert y A
    have hIind : IsIndependent G I := by
      intro a ha b hb hab
      simp only [I, Finset.mem_insert] at ha hb
      rcases ha with rfl | ha
      · rcases hb with rfl | hb
        · exact G.irrefl hab
        · exact pendantF_not_adj_center G (hAM.1 hb) hab
      · rcases hb with rfl | hb
        · exact pendantF_not_adj_center G (hAM.1 ha) (G.adj_symm hab)
        · exact hAM.2.1 ha hb hab
    have hIM : IsMaximalIndependent G I := by
      refine ⟨by simp, hIind, ?_⟩
      intro w _ hwI
      by_cases hwy : G.Adj y w
      · exact ⟨y, by simp [I], hwy⟩
      · have hwyne : w ≠ y := by
          intro h
          subst w
          exact hwI (by simp [I])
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
          exact hwI (by simp [I, hwA])
        rcases hAM.2.2 hwF hwA with ⟨a, haA, haw⟩
        exact ⟨a, by simp [I, haA], haw⟩
    refine ⟨I, (mem_maximalIndependentSetsContaining_iff G).2
      ⟨hIM, by simp [I]⟩, ?_⟩
    ext a
    simp only [I, Finset.mem_erase, Finset.mem_insert]
    constructor
    · rintro ⟨hay, ha | ha⟩
      · exact (hay ha).elim
      · exact ha
    · intro ha
      exact ⟨fun h => ((mem_pendantF_iff G).1 (hAM.1 ha)).2.1 h,
        Or.inr ha⟩
end GreedyUniformity
