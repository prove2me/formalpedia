-- Prove2me | solution 1 for FoundationsML.MultiClass.adaboost_mh_single_label_improved_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T15:48:47.123099+00:00
-- url     : https://prove2.me/submissions/72994974-32ab-4017-9a75-329b5cac0962

import Theorems.hex_7a.hex_fd.Thm_FoundationsML_MultiClass_adaboost_mo_training_error_bound

open Finset in
theorem solution (m k T : ℕ) (hm : 0 < m) (hk : 0 < k) (y : Fin m → Fin k)
    (α : ℕ → ℝ) (h : ℕ → Fin m → Fin k → ℝ) (D : ℕ → Fin m → Fin k → ℝ) (Z : ℕ → ℝ)
    (hD0 : ∀ i l, D 0 i l = 1 / ((m : ℝ) * k))
    (hZ : ∀ t, Z t = ∑ i, ∑ l, D t i l *
      Real.exp (-(α t * (if l = y i then 1 else -1) * h t i l)))
    (hD : ∀ t i l, D (t + 1) i l = D t i l *
      Real.exp (-(α t * (if l = y i then 1 else -1) * h t i l)) / Z t) :
    ((univ.filter (fun i => ∃ l, l ≠ y i ∧
        ∑ t ∈ range T, α t * h t i (y i) ≤ ∑ t ∈ range T, α t * h t i l)).card : ℝ) / m ≤
      k / 2 * ∏ t ∈ range T, Z t := by
  have hcode : ∀ l1 l2 : Fin k, l1 ≠ l2 →
      (2 : ℝ) ≤ (((({l1} : Finset (Fin k)) \ {l2}) ∪ (({l2} : Finset (Fin k)) \ {l1})).card : ℝ) := by
    intro l1 l2 hne
    have e1 : ({l1} : Finset (Fin k)) \ {l2} = {l1} := by
      ext x; simp only [mem_sdiff, mem_singleton]; constructor
      · exact fun h => h.1
      · intro h; exact ⟨h, by rw [h]; exact hne⟩
    have e2 : ({l2} : Finset (Fin k)) \ {l1} = {l2} := by
      ext x; simp only [mem_sdiff, mem_singleton]; constructor
      · exact fun h => h.1
      · intro h; exact ⟨h, by rw [h]; exact fun h' => hne h'.symm⟩
    rw [e1, e2, card_union_of_disjoint (disjoint_singleton.2 hne)]
    simp
  have hZ' : ∀ t, Z t = ∑ i, ∑ l, D t i l *
      Real.exp (-(α t * (if l ∈ ({y i} : Finset (Fin k)) then 1 else -1) * h t i l)) := by
    intro t; simp only [mem_singleton]; exact hZ t
  have hD' : ∀ t i l, D (t + 1) i l = D t i l *
      Real.exp (-(α t * (if l ∈ ({y i} : Finset (Fin k)) then 1 else -1) * h t i l)) / Z t := by
    intro t i l; simp only [mem_singleton]; exact hD t i l
  have key := (FoundationsML.MultiClass.adaboost_mo_training_error_bound m k k T hm hk y
    (fun l => {l}) 2 two_pos hcode α h D Z hD0 hZ' hD').2
  -- Eq. (21)
  have eq21 : ∀ (F : Fin k → ℝ) (l : Fin k),
      ∑ y', Real.exp (-((if y' ∈ ({l} : Finset (Fin k)) then 1 else -1) * F y')) =
        Real.exp (-F l) - Real.exp (F l) + ∑ y', Real.exp (F y') := by
    intro F l
    rw [← add_sum_erase _ _ (mem_univ l), ← add_sum_erase _ (fun y' => Real.exp (F y')) (mem_univ l)]
    have : ∑ y' ∈ univ.erase l, Real.exp (-((if y' ∈ ({l} : Finset (Fin k)) then 1 else -1) * F y')) =
        ∑ y' ∈ univ.erase l, Real.exp (F y') := by
      refine sum_congr rfl fun y' hy' => ?_
      rw [if_neg (by simpa using ne_of_mem_erase hy')]
      ring_nf
    rw [this, if_pos (mem_singleton_self l)]
    ring_nf
  refine le_trans ?_ key
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Nat.cast_le.2
  apply card_le_card
  intro i hi
  simp only [mem_filter, mem_univ, true_and] at hi ⊢
  obtain ⟨l, hl, hle⟩ := hi
  refine ⟨l, hl, ?_⟩
  rw [eq21, eq21]
  have h1 := Real.exp_le_exp.2 hle
  have h2 := Real.exp_le_exp.2 (neg_le_neg hle)
  linarith
