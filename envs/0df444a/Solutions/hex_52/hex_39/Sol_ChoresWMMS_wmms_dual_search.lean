-- Prove2me | solution 1 for ChoresWMMS.wmms_dual_search
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T00:44:49.574135+00:00
-- url     : https://prove2.me/submissions/47c854eb-402c-4469-82c4-a462225983cf

import Theorems.hex_51.hex_8b.Thm_ChoresWMMS_dual_approximation_search
import Theorems.hex_fd.hex_e2.Thm_ChoresWMMS_wmms_search_interval

open Finset ChoresWMMS

theorem solution {N M : Type} [Fintype N] [DecidableEq N] [Nonempty N] [Fintype M] [DecidableEq M]
    (I : Instance N M) (hI : I.Valid) (i : N) (δ ε : ℝ) (hδ : 0 < δ) (hε : 0 ≤ ε)
    (acc : ℕ → Prop) [DecidablePred acc]
    (hcomplete : ∀ k, WMMS I i ≤ (I.w i * I.cost i univ / ∑ l, I.w l) * (1 + δ) ^ k → acc k)
    (hsound : ∀ k, acc k →
      WMMS I i ≤ (1 + ε) * ((I.w i * I.cost i univ / ∑ l, I.w l) * (1 + δ) ^ k)) :
    ∃ k : ℕ, k ≤ ⌈((Fintype.card N : ℝ) - 1) / δ⌉₊ ∧ acc k ∧ (∀ k' < k, ¬ acc k') ∧
      WMMS I i ≤ (1 + ε) * ((I.w i * I.cost i univ / ∑ l, I.w l) * (1 + δ) ^ k) ∧
      (1 + ε) * ((I.w i * I.cost i univ / ∑ l, I.w l) * (1 + δ) ^ k) ≤
        (1 + ε) * (1 + δ) * WMMS I i := by
  obtain ⟨j, -, hj⟩ := Finset.exists_max_image (univ : Finset N) (fun k => I.w k) univ_nonempty
  obtain ⟨h1, h2, h3⟩ := wmms_search_interval I hI i j (fun k => hj k (mem_univ k))
  have hS : 0 < ∑ l, I.w l := Finset.sum_pos (fun k _ => hI.1 k) univ_nonempty
  have hL : 0 ≤ I.w i * I.cost i univ / ∑ l, I.w l :=
    div_nonneg (mul_nonneg (le_of_lt (hI.1 i)) (Finset.sum_nonneg fun e _ => hI.2 i e))
      (le_of_lt hS)
  exact dual_approximation_search (Fintype.card N) _ (WMMS I i) δ ε hL h1 (le_trans h2 h3)
    hδ hε acc hcomplete hsound
