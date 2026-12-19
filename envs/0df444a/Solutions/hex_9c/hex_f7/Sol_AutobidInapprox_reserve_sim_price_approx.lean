-- Prove2me | solution 1 for AutobidInapprox.reserve_sim_price_approx
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T21:28:14.318472+00:00
-- url     : https://prove2.me/submissions/d1f57886-d59c-47e3-9b21-86c462d9175b

import Mathlib
import Theorems.hex_d5.hex_a3.Thm_AutobidInapprox_lemma_B_1_approx_embedded

noncomputable section
open Classical

open AutobidInapprox in
theorem solution {N S : Type} [Fintype N] [Fintype S] (I : Instance N S)
    (r β : ℝ) (A B o : N) (j₁ j₂ t : S) (hAB : A ≠ B) (hoA : o ≠ A) (hoB : o ≠ B)
    (h12 : j₁ ≠ j₂) (h1t : j₁ ≠ t) (h2t : j₂ ≠ t)
    (vA1 : I.val A j₁ = 0) (vA2 : I.val A j₂ = 2 * r) (vAt : I.val A t = r)
    (vB1 : I.val B j₁ = r / 2) (vB2 : I.val B j₂ = r) (vBt : I.val B t = r / 2)
    (vA0 : ∀ j, j ≠ j₁ → j ≠ j₂ → j ≠ t → I.val A j = 0)
    (vB0 : ∀ j, j ≠ j₁ → j ≠ j₂ → j ≠ t → I.val B j = 0)
    (v1 : ∀ i, i ≠ A → i ≠ B → I.val i j₁ = 0) (v2 : ∀ i, i ≠ A → i ≠ B → I.val i j₂ = 0)
    (vt : ∀ i, i ≠ A → i ≠ B → i ≠ o → I.val i t = 0)
    (hr : 0 < r) (hβ0 : 0 ≤ β) (hβ : β < 1 / 6) (hM : 2 < (1 - β) * I.M)
    (m : N → ℝ) (x : N → S → ℝ) (h : I.IsApproxEquilibrium β m x) :
    r ≤ I.highestOther m o t ∧ (1 - β) ^ 2 * I.highestOther m o t ≤ r := by
  obtain ⟨-, -, -, hlo, hhi⟩ := lemma_B_1_approx_embedded I r β A B j₁ j₂ t hAB h12 h1t h2t
    vA1 vA2 vAt vB1 vB2 vBt vA0 vB0 v1 v2 hr hβ0 hβ hM m x h
  have hmA := (h.1 A).1
  have bid : ∀ i j, I.bid m i j = m i * I.val i j := fun _ _ => rfl
  have hho : I.highestOther m o t = max (m A * r) (m B * (r / 2)) := by
    apply le_antisymm
    · unfold Instance.highestOther
      refine (Finset.fold_max_le _).2 ⟨le_max_of_le_left (by nlinarith), ?_⟩
      intro i hi
      have hio : i ≠ o := Finset.ne_of_mem_erase hi
      by_cases hiA : i = A
      · rw [hiA, bid, vAt]; exact le_max_left _ _
      by_cases hiB : i = B
      · rw [hiB, bid, vBt]; exact le_max_right _ _
      rw [bid, vt i hiA hiB hio, mul_zero]
      exact le_max_of_le_left (by nlinarith)
    · apply max_le
      · have : I.bid m A t ≤ I.highestOther m o t :=
          (Finset.le_fold_max _).2
            (Or.inr ⟨A, Finset.mem_erase.2 ⟨Ne.symm hoA, Finset.mem_univ _⟩, le_rfl⟩)
        rwa [bid, vAt] at this
      · have : I.bid m B t ≤ I.highestOther m o t :=
          (Finset.le_fold_max _).2
            (Or.inr ⟨B, Finset.mem_erase.2 ⟨Ne.symm hoB, Finset.mem_univ _⟩, le_rfl⟩)
        rwa [bid, vBt] at this
  rw [hho]
  exact ⟨hlo, hhi⟩
