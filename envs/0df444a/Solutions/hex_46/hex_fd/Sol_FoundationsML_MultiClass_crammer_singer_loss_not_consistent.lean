-- Prove2me | solution 1 for FoundationsML.MultiClass.crammer_singer_loss_not_consistent
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T04:04:44.736217+00:00
-- url     : https://prove2.me/submissions/d6785948-95fc-427d-a95e-3fd206eba288

import Mathlib

open Finset

theorem solution :
    let ψ : ℝ → ℝ → ℝ → ℝ := fun u₁ u₂ u₃ =>
      (3/7) * max (1 - u₁ + max u₂ u₃) 0 + (2/7) * max (1 - u₂ + max u₁ u₃) 0 +
        (2/7) * max (1 - u₃ + max u₁ u₂) 0
    let p : Fin 3 → ℝ := ![3/7, 2/7, 2/7]
    -- Lemma 12
    ((∀ u₁ u₂ u₃, 1 ≤ ψ u₁ u₂ u₃) ∧ ψ 1 1 1 = 1) ∧
    -- Theorem 7
    (∀ δ > 0, ψ 1 1 (1 + δ/2) < 1 + δ ∧ (1 : ℝ) < 1 + δ/2 ∧
      (∀ t, 1 - p 0 ≤ 1 - p t) ∧ 1 - p 2 = (1 - p 0) + 1/7) ∧
    -- generalization to k labels with all class probabilities ≤ 1/2
    (∀ (k : ℕ) (hk : 2 ≤ k) (q : Fin k → ℝ), (∀ y, 0 ≤ q y) → ∑ y, q y = 1 →
      (∀ y, q y ≤ 1/2) →
      let L : Fin k → (Fin k → ℝ) → ℝ := fun y u =>
        univ.sup' (univ_nonempty_iff.2 ⟨⟨0, by omega⟩⟩)
          (fun j => if j = y then 0 else max 0 (1 - u y + u j))
      (∀ u, 1 ≤ ∑ y, q y * L y u) ∧ (∀ c : ℝ, ∑ y, q y * L y (fun _ => c) = 1) ∧
      ∀ t : Fin k, ∀ δ > 0, ∃ u : Fin k → ℝ, (∀ j, j ≠ t → u j < u t) ∧
        ∑ y, q y * L y u < 1 + δ) := by
  intro ψ p
  refine ⟨⟨fun u₁ u₂ u₃ => ?_, by simp only [ψ]; norm_num⟩, fun δ hδ => ?_, ?_⟩
  · simp only [ψ]
    have h1 := le_max_left (1 - u₁ + max u₂ u₃) 0
    have h2 := le_max_left (1 - u₂ + max u₁ u₃) 0
    have h3 := le_max_left (1 - u₃ + max u₁ u₂) 0
    rcases le_total u₂ u₃ with a | a <;> rcases le_total u₁ u₃ with b | b <;>
      rcases le_total u₁ u₂ with c | c <;>
      simp only [max_eq_left, max_eq_right, a, b, c] at h1 h2 h3 ⊢ <;> linarith
  · refine ⟨?_, by linarith, fun t => ?_, by simp [p]; norm_num⟩
    · simp only [ψ]
      have e1 : max (1 : ℝ) (1 + δ/2) = 1 + δ/2 := max_eq_right (by linarith)
      have e2 : max (1 - (1 + δ/2) + max (1:ℝ) 1) 0 ≤ 1 := by
        apply max_le _ (by norm_num)
        rw [max_self]; linarith
      have e3 : max (1 - 1 + max (1:ℝ) (1 + δ/2)) 0 = 1 + δ/2 := by
        rw [e1, max_eq_left (by linarith : (0:ℝ) ≤ 1 - 1 + (1 + δ/2))]; ring
      rw [e3]
      linarith
    · fin_cases t <;> simp [p] <;> norm_num
  · intro k hk q hq0 hq1 hqh L
    have : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
    have hL0 : ∀ y u, 0 ≤ L y u := fun y u =>
      le_trans (by simp) (le_sup' _ (mem_univ y))
    have hLge : ∀ y u j, j ≠ y → 1 - u y + u j ≤ L y u := by
      intro y u j hj
      refine le_trans ?_ (le_sup' _ (mem_univ j))
      simp only [if_neg hj]; exact le_max_right _ _
    refine ⟨fun u => ?_, fun c => ?_, fun t δ hδ => ?_⟩
    · obtain ⟨a, -, ha⟩ := exists_max_image univ u univ_nonempty
      have hne : (univ.erase a).Nonempty := by
        obtain ⟨b, hb⟩ : ∃ b : Fin k, b ≠ a := by
          by_cases h0 : a = ⟨0, by omega⟩
          · exact ⟨⟨1, by omega⟩, by rw [h0]; simp [Fin.ext_iff]⟩
          · exact ⟨⟨0, by omega⟩, Ne.symm h0⟩
        exact ⟨b, mem_erase.2 ⟨hb, mem_univ b⟩⟩
      obtain ⟨b, hb, hbm⟩ := exists_max_image (univ.erase a) u hne
      have hba : b ≠ a := (mem_erase.1 hb).1
      set d := u a - u b with hd
      have hcmp : ∀ y, q y * ((1 + d) - (if y = a then 2 * d else 0)) ≤ q y * L y u := by
        intro y
        apply mul_le_mul_of_nonneg_left _ (hq0 y)
        by_cases hy : y = a
        · rw [if_pos hy, hy]; have := hLge a u b hba; linarith
        · rw [if_neg hy]
          have := hLge y u a (Ne.symm hy)
          have := hbm y (mem_erase.2 ⟨hy, mem_univ y⟩)
          linarith
      have hsum := sum_le_sum fun y (_ : y ∈ univ) => hcmp y
      have hcalc : ∑ y, q y * ((1 + d) - (if y = a then 2 * d else 0)) =
          (1 + d) - 2 * d * q a := by
        simp only [mul_sub, sum_sub_distrib, ← sum_mul, hq1, mul_ite, mul_zero]
        rw [sum_ite_eq' univ a (fun y => q y * (2 * d))]
        simp; ring
      have hd0 : 0 ≤ d := by have := ha b (mem_univ b); linarith
      have := hqh a
      nlinarith
    · have hc : ∀ y, L y (fun _ => c) = 1 := by
        intro y
        apply le_antisymm
        · refine sup'_le _ _ fun j _ => ?_
          split_ifs
          · norm_num
          · simp
        · obtain ⟨j, hj⟩ : ∃ j : Fin k, j ≠ y := by
            by_cases h0 : y = ⟨0, by omega⟩
            · exact ⟨⟨1, by omega⟩, by rw [h0]; simp [Fin.ext_iff]⟩
            · exact ⟨⟨0, by omega⟩, Ne.symm h0⟩
          have := hLge y (fun _ => c) j hj
          linarith
      simp only [hc, mul_one, hq1]
    · set η := δ / 2 with hηdef
      have hη : 0 < η := half_pos hδ
      refine ⟨fun j => if j = t then η else 0, fun j hj => ?_, ?_⟩
      · simp only [if_neg hj]; exact hη
      · have hb : ∀ y, L y (fun j => if j = t then η else 0) ≤ 1 + η := by
          intro y
          refine sup'_le _ _ fun j _ => ?_
          by_cases hj : j = y
          · simp only [if_pos hj]; linarith
          · simp only [if_neg hj]
            apply max_le (by linarith)
            by_cases hy : y = t <;> by_cases hjt : j = t <;> simp only [hy, hjt, if_true,
              if_false] <;> linarith
        have := sum_le_sum fun y (_ : y ∈ univ) =>
          mul_le_mul_of_nonneg_left (hb y) (hq0 y)
        rw [← sum_mul, hq1, one_mul] at this
        linarith
