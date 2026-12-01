-- Prove2me | solution 1 for GreedyUniformity.fibreCount_eq_zero_of_not_maximal
-- status  : ACCEPTED   (prove)
-- author  : @HaZeLnU7
-- created : 2026-11-30T18:50:12.071281+00:00
-- url     : https://prove2.me/submissions/8e52c284-1540-43b5-8104-d1c65b3d68c7

import Definitions.hex_68.hex_b0.Def_GreedyUniformity_Model
import Definitions.hex_9d.hex_7a.Def_GreedyUniformity_Basic
set_option autoImplicit true
open GreedyUniformity
universe u

namespace HZGreedy
variable {V : Type u} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem step_indep {I : Finset V} (hI : IsIndependent G I) (v : V) :
    IsIndependent G (greedyStep G I v) := by
  unfold greedyStep
  split_ifs with h
  · exact hI
  · push_neg at h
    intro a ha b hb
    rw [Finset.mem_insert] at ha hb
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · exact G.irrefl
    · exact fun hab => h b hb hab.symm
    · exact h a ha
    · exact hI ha hb

theorem scan_indep (l : List V) : ∀ {I : Finset V}, IsIndependent G I →
    IsIndependent G (greedyScan G I l) := by
  induction l with
  | nil => intro I hI; exact hI
  | cons v l ih => intro I hI; exact ih (step_indep G hI v)

theorem subset_step (I : Finset V) (v : V) : I ⊆ greedyStep G I v := by
  unfold greedyStep; split_ifs
  · exact le_rfl
  · exact Finset.subset_insert _ _

theorem subset_scan (l : List V) : ∀ (I : Finset V), I ⊆ greedyScan G I l := by
  induction l with
  | nil => intro I; exact le_rfl
  | cons v l ih => intro I; exact (subset_step G I v).trans (ih _)

theorem mem_or_adj (l : List V) : ∀ (I : Finset V) {w : V}, w ∈ l →
    w ∈ greedyScan G I l ∨ ∃ u ∈ greedyScan G I l, G.Adj u w := by
  induction l with
  | nil => intro I w hw; simp at hw
  | cons v l ih =>
    intro I w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · show w ∈ greedyScan G (greedyStep G I w) l ∨ ∃ u ∈ greedyScan G (greedyStep G I w) l, G.Adj u w
      by_cases h : ∃ u ∈ I, G.Adj u w
      · obtain ⟨u, hu, huw⟩ := h
        exact Or.inr ⟨u, subset_scan G l _ (subset_step G I w hu), huw⟩
      · left
        apply subset_scan G l
        unfold greedyStep; rw [if_neg h]; exact Finset.mem_insert_self _ _
    · exact ih _ hw

theorem list_maximal (l : List V) (hall : ∀ v : V, v ∈ l) :
    IsMaximalIndependent G (greedyList G l) := by
  refine ⟨Finset.subset_univ _, scan_indep G l (fun a ha => by simp at ha), ?_⟩
  intro w _ hw
  rcases mem_or_adj G l ∅ (hall w) with h | h
  · exact absurd h hw
  · exact h

theorem output_maximal {l : List V} (hl : IsVertexOrder l) :
    IsMaximalIndependent G (greedyOutput G l) := by
  classical
  letI : DecidableRel G.Adj := Classical.decRel _
  unfold greedyOutput
  exact list_maximal G l (fun v => hl.mem_iff.mpr (Finset.mem_toList.mpr (Finset.mem_univ v)))

end HZGreedy

variable {V : Type u} [Fintype V] [DecidableEq V]
theorem solution (G : SimpleGraph V) {I : Finset V}
    (hI : ¬ IsMaximalIndependent G I) : fibreCount G I = 0 := by
  classical
  unfold fibreCount fibre
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro l hl heq
  apply hI
  rw [← heq]
  apply HZGreedy.output_maximal
  unfold vertexOrders at hl
  rw [List.mem_toFinset, List.mem_permutations] at hl
  exact hl
