-- Prove2me | solution 1 for DirectedGlobalMincut.Sampling.minimal_cuts_crossing_budget
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:10:29.323906+00:00
-- url     : https://prove2.me/submissions/76f62195-2181-4501-acf8-0973c259254d

import Mathlib
import Theorems.hex_93.hex_6d.Thm_DirectedGlobalMincut_Sampling_minimal_rooted_min_cuts_disjoint
import Theorems.hex_0d.hex_e3.Thm_DirectedGlobalMincut_Sampling_tree_card
import Theorems.hex_5b.hex_ca.Thm_DirectedGlobalMincut_Sampling_arborescence_crosses

open Classical
open DirectedGlobalMincut.Sampling
open BasicPackArb.Main

theorem solution {n m : ℕ} (G : Graph n m) (r : Fin n) (w : Fin m → ℝ)
    (hw : ∀ e, 0 ≤ w e) (T : Finset (Fin m)) (hT : IsTree G r T) :
    let M := Finset.univ.filter (fun S : Finset (Fin n) => IsRootedMinimum G w r S ∧
      ∀ S', IsRootedMinimum G w r S' → S' ⊆ S → S' = S)
    ∑ S ∈ M, (T ∩ G.enteringArcs S).card ≤ n - 1 ∧
      M.card + (M.filter (fun S => ¬ OneRespects G T S)).card ≤ n - 1 := by
  intro M
  have hdisj := (minimal_rooted_min_cuts_disjoint G r w hw).1
  have hsum : ∑ S ∈ M, (T ∩ G.enteringArcs S).card ≤ n - 1 := by
    rw [← Finset.card_biUnion]
    · rw [← (tree_card G r T hT).1]
      apply Finset.card_le_card
      intro e he
      obtain ⟨S, -, hS⟩ := Finset.mem_biUnion.1 he
      exact (Finset.mem_inter.1 hS).1
    · intro S₁ h₁ S₂ h₂ hne
      show Disjoint (T ∩ G.enteringArcs S₁) (T ∩ G.enteringArcs S₂)
      rw [Finset.disjoint_left]
      intro e he1 he2
      have a1 := (Finset.mem_filter.1 (Finset.mem_inter.1 he1).2).2.2
      have a2 := (Finset.mem_filter.1 (Finset.mem_inter.1 he2).2).2.2
      exact Finset.disjoint_left.1 (hdisj S₁ h₁ S₂ h₂ hne) a1 a2
  refine ⟨hsum, le_trans ?_ hsum⟩
  have e1 : M.card = ∑ S ∈ M, 1 := Finset.card_eq_sum_ones M
  have e2 : (M.filter (fun S => ¬ OneRespects G T S)).card =
      ∑ S ∈ M, if ¬ OneRespects G T S then 1 else 0 := Finset.card_filter _ _
  rw [e1, e2, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro S hS
  have hm := (Finset.mem_filter.1 hS).2.1
  have h1 := arborescence_crosses G r T hT S hm.1
  unfold OneRespects
  split_ifs with h <;> omega
