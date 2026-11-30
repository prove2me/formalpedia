-- Prove2me | solution 1 for FoundationsML.MultiClass.pruned_tree_lambda_unique
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T04:36:44.374807+00:00
-- url     : https://prove2.me/submissions/ab8a3c5a-3a7e-4a8f-90c2-bf9fbae88093

import Definitions.hex_6c.hex_ae.Def_FoundationsML_MultiClass_CostTree

open FoundationsML.MultiClass FoundationsML.MultiClass.CostTree

noncomputable def pruneBest (lam : ℝ) : CostTree → CostTree
  | CostTree.leaf c => CostTree.leaf c
  | CostTree.node c l r =>
      if c + lam ≤ objective lam (pruneBest lam l) + objective lam (pruneBest lam r)
      then CostTree.leaf c else CostTree.node c (pruneBest lam l) (pruneBest lam r)

lemma obj_leaf (lam c : ℝ) : objective lam (CostTree.leaf c) = c + lam := by
  simp [objective, leafCost, numLeaves]

lemma obj_node (lam c : ℝ) (l r : CostTree) :
    objective lam (CostTree.node c l r) = objective lam l + objective lam r := by
  simp only [objective, leafCost, numLeaves, Nat.cast_add]; ring

lemma pruneBest_isPruning (lam : ℝ) : ∀ T : CostTree, IsPruning (pruneBest lam T) T
  | CostTree.leaf c => by simp only [pruneBest]; exact IsPruning.leaf c
  | CostTree.node c l r => by
      simp only [pruneBest]
      split_ifs
      · exact IsPruning.collapse c l r
      · exact IsPruning.node c (pruneBest_isPruning lam l) (pruneBest_isPruning lam r)

lemma pruneBest_min (lam : ℝ) : ∀ T T' : CostTree, IsPruning T' T →
    objective lam (pruneBest lam T) ≤ objective lam T' := by
  intro T T' h
  induction h with
  | leaf c => simp [pruneBest]
  | collapse c l r =>
      simp only [pruneBest]
      split_ifs with hc
      · exact le_refl _
      · rw [obj_node, obj_leaf]; push_neg at hc; exact hc.le
  | node c hl hr ihl ihr =>
      simp only [pruneBest]
      split_ifs with hc
      · rw [obj_leaf, obj_node]; linarith
      · rw [obj_node, obj_node]; linarith

lemma pruneBest_smallest (lam : ℝ) : ∀ T T' : CostTree, IsPruning T' T →
    objective lam T' = objective lam (pruneBest lam T) → IsPruning (pruneBest lam T) T' := by
  intro T T' h
  induction h with
  | leaf c => intro _; simp only [pruneBest]; exact IsPruning.leaf c
  | collapse c l r =>
      intro he
      simp only [pruneBest] at he ⊢
      split_ifs with hc
      · exact IsPruning.leaf c
      · rw [if_neg hc, obj_leaf, obj_node] at he; push_neg at hc; linarith
  | @node c l l' r r' hl hr ihl ihr =>
      intro he
      have ml := pruneBest_min lam l l' hl
      have mr := pruneBest_min lam r r' hr
      simp only [pruneBest] at he ⊢
      split_ifs with hc
      · exact IsPruning.collapse c l' r'
      · rw [if_neg hc, obj_node, obj_node] at he
        exact IsPruning.node c (ihl (by linarith)) (ihr (by linarith))

lemma numLeaves_pos : ∀ T : CostTree, 1 ≤ numLeaves T
  | CostTree.leaf _ => by simp [numLeaves]
  | CostTree.node _ l r => by
      have := numLeaves_pos l; simp only [numLeaves]; omega

lemma isPruning_numLeaves_le : ∀ {A B : CostTree}, IsPruning A B → numLeaves A ≤ numLeaves B := by
  intro A B h
  induction h with
  | leaf c => exact le_refl _
  | collapse c l r =>
      have := numLeaves_pos l; have := numLeaves_pos r; simp only [numLeaves]; omega
  | node c hl hr ihl ihr => simp only [numLeaves]; omega

lemma isPruning_eq_of_numLeaves : ∀ {A B : CostTree}, IsPruning A B →
    numLeaves A = numLeaves B → A = B := by
  intro A B h
  induction h with
  | leaf c => intro _; rfl
  | collapse c l r =>
      intro he
      have := numLeaves_pos l; have := numLeaves_pos r
      simp only [numLeaves] at he; omega
  | @node c l l' r r' hl hr ihl ihr =>
      intro he
      have h1 := isPruning_numLeaves_le hl
      have h2 := isPruning_numLeaves_le hr
      simp only [numLeaves] at he
      rw [ihl (by omega), ihr (by omega)]

theorem solution (lam : ℝ) (T : CostTree) :
    ∃! Ts : CostTree, IsPruning Ts T ∧
      (∀ T' : CostTree, IsPruning T' T → objective lam Ts ≤ objective lam T') ∧
      (∀ T' : CostTree, IsPruning T' T → objective lam T' = objective lam Ts →
        numLeaves Ts ≤ numLeaves T') := by
  refine ⟨pruneBest lam T, ⟨pruneBest_isPruning lam T, pruneBest_min lam T, ?_⟩, ?_⟩
  · intro T' hT' he
    exact isPruning_numLeaves_le (pruneBest_smallest lam T T' hT' he)
  · rintro T1 ⟨h1, hmin1, hsmall1⟩
    have heq : objective lam T1 = objective lam (pruneBest lam T) :=
      le_antisymm (hmin1 _ (pruneBest_isPruning lam T)) (pruneBest_min lam T T1 h1)
    have hp := pruneBest_smallest lam T T1 h1 heq
    have hle := hsmall1 (pruneBest lam T) (pruneBest_isPruning lam T) heq.symm
    exact (isPruning_eq_of_numLeaves hp (le_antisymm (isPruning_numLeaves_le hp) hle)).symm
