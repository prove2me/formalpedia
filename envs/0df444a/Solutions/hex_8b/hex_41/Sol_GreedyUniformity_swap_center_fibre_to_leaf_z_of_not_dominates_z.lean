-- Prove2me | solution 1 for GreedyUniformity.swap_center_fibre_to_leaf_z_of_not_dominates_z
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T19:01:58.948737+00:00
-- url     : https://prove2.me/submissions/9a076b64-d0a1-4cc0-8edc-58f087847332

module
public import Definitions.hex_5d.hex_71.Def_GreedyUniformity_MultiLeaf
public import Definitions.hex_25.hex_87.Def_GreedyUniformity_OneLeaf
public import Theorems.hex_9f.hex_4d.Thm_GreedyUniformity_precedes_map_equiv
public import Theorems.hex_1f.hex_fa.Thm_GreedyUniformity_pendantLeaves_eq_singleton_of_card_eq_one
public import Theorems.hex_9e.hex_6f.Thm_GreedyUniformity_leaf_z_insert_maximal_of_not_dominates_z
public import Theorems.hex_da.hex_91.Thm_GreedyUniformity_fibre_mem_iff
public import Theorems.hex_e8.hex_61.Thm_GreedyUniformity_greedyOutput_eq_of_priorityCertificate
public import Theorems.hex_79.hex_39.Thm_GreedyUniformity_map_equiv_isVertexOrder
public import Theorems.hex_2e.hex_2f.Thm_GreedyUniformity_mem_maximalIndependentSetsContaining_iff
public import Theorems.hex_da.hex_ad.Thm_GreedyUniformity_mem_maximalIndependentSetsExcluding_iff
public import Theorems.hex_6a.hex_18.Thm_GreedyUniformity_mem_maximalIndependentSets_iff
public import Theorems.hex_6d.hex_7c.Thm_GreedyUniformity_mem_pendantF_iff
public import Theorems.hex_39.hex_e1.Thm_GreedyUniformity_mem_pendantLeaves_iff
public import Theorems.hex_1b.hex_ba.Thm_GreedyUniformity_pendantLeaves_unique_neighbor
public import Theorems.hex_b5.hex_bf.Thm_GreedyUniformity_priorityCertificate_iff_greedyOutput_eq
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
    (hdom : ¬ ∃ a ∈ A, G.Adj a z)
    {l : List V} (hl : l ∈ fibre G (insert y A)) :
    l.map (Equiv.swap x y) ∈ fibre G (insert x (insert z A)) := by
  classical
  let σ : Equiv.Perm V := Equiv.swap x y
  have hxy : x ≠ y := ((mem_pendantLeaves_iff G).1 hx |>.2).ne.symm
  have hyA : y ∉ A := by
    intro hyA
    exact ((mem_pendantF_iff G).1 (hA.1 hyA)).2.1 rfl
  have hxA : x ∉ A := by
    intro hxA
    exact ((mem_pendantF_iff G).1 (hA.1 hxA)).2.2 hx
  have hL := pendantLeaves_eq_singleton_of_card_eq_one G hx hcard
  have hdata := (fibre_mem_iff G (insert y A) l).1 hl
  have hcert : PriorityCertificate G (insert y A) l :=
    (priorityCertificate_iff_greedyOutput_eq G hdata.1).2 hdata.2
  have horder' : IsVertexOrder (l.map σ) :=
    map_equiv_isVertexOrder σ hdata.1
  apply (fibre_mem_iff G (insert x (insert z A)) (l.map σ)).2
  refine ⟨horder', ?_⟩
  apply greedyOutput_eq_of_priorityCertificate G
  refine ⟨horder',
    leaf_z_insert_maximal_of_not_dominates_z
      G hyz hleaf hx hcard hA hdom, ?_⟩
  intro w hw
  by_cases hwy : w = y
  · subst w
    have hxIy : x ∉ insert y A := by
      simp [hxy, hxA]
    rcases hcert.2.2 hxIy with ⟨u, hu, huxadj, hprec⟩
    have huy : u = y :=
      pendantLeaves_unique_neighbor G hleaf hx (G.adj_symm huxadj)
    subst u
    refine ⟨x, by simp, G.adj_symm ((mem_pendantLeaves_iff G).1 hx |>.2), ?_⟩
    simpa [σ] using (precedes_map_equiv σ hprec)
  · have hwx : w ≠ x := by
      intro hwx
      subst w
      exact hw (by simp)
    have hwz : w ≠ z := by
      intro hwz
      subst w
      exact hw (by simp)
    have hwA : w ∉ A := by
      intro hwA
      exact hw (by simp [hwA])
    have hwIy : w ∉ insert y A := by
      simp [hwy, hwA]
    rcases hcert.2.2 hwIy with ⟨u, hu, hadj, hprec⟩
    have huA : u ∈ A := by
      rcases Finset.mem_insert.mp hu with huy | huA
      · subst u
        have hwL : w ∈ pendantLeaves G y z :=
          (mem_pendantLeaves_iff G).2 ⟨hwz, hadj⟩
        have hwxeq : w = x := by
          rw [hL] at hwL
          simpa using hwL
        exact (hwx hwxeq).elim
      · exact huA
    have hux : u ≠ x := by
      intro h
      subst u
      exact hxA huA
    have huy : u ≠ y := by
      intro h
      subst u
      exact hyA huA
    refine ⟨u, by simp [huA], hadj, ?_⟩
    have hp := precedes_map_equiv σ hprec
    have hfixu : σ u = u :=
      Equiv.swap_apply_of_ne_of_ne hux huy
    have hfixw : σ w = w :=
      Equiv.swap_apply_of_ne_of_ne hwx hwy
    simpa [hfixu, hfixw] using hp
end GreedyUniformity
