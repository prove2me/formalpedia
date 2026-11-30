-- Prove2me | solution 1 for DirectedGlobalMincut.Sampling.real_weight_sampling_amplified
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T18:34:56.642458+00:00
-- url     : https://prove2.me/submissions/76ffba80-f747-4bef-87ca-e55d78c7fdeb

import Mathlib
import Theorems.hex_27.hex_75.Thm_DirectedGlobalMincut_Sampling_real_weight_tree_sampling

open Classical
open DirectedGlobalMincut.Sampling BasicPackArb.Main

theorem solution {n m : ℕ} (G : Graph n m) (r : Fin n) (w : Fin m → ℝ)
    (hw : ∀ e, 0 ≤ w e) (lam : ℝ) (hlam : 0 < lam)
    (hcut : ∀ S, IsRootedCut r S → lam ≤ ∑ e ∈ G.enteringArcs S, w e)
    (L : ℝ) (hL0 : 0 < L) (hL : L ≤ lam) :
    ∃ (k : ℕ) (c : Fin k → ℝ) (U : Fin k → Finset (Fin m)), (∀ i, 0 ≤ c i) ∧ ∑ i, c i = 1 ∧
      (∀ i, IsTree G r (U i)) ∧
      ∀ S, IsRootedCut r S → ∀ R : ℕ,
        ∑ σ : Fin R → Fin k, (∏ i, c (σ i)) *
          (if ∀ i, ¬ OneRespects G (U (σ i)) S then 1 else 0) ≤
          ((∑ e ∈ G.enteringArcs S, w e) / L - 1) ^ R := by
  obtain ⟨k, c, U, hc0, hc1, hU, -, hres⟩ := real_weight_tree_sampling G r w hw lam hlam hcut L hL0 hL
  refine ⟨k, c, U, hc0, hc1, hU, fun S hS R => ?_⟩
  set p : ℝ := ∑ j, c j * (if ¬ OneRespects G (U j) S then 1 else 0) with hp
  have hprod : ∀ σ : Fin R → Fin k, (∏ i, c (σ i)) *
      (if ∀ i, ¬ OneRespects G (U (σ i)) S then (1 : ℝ) else 0) =
      ∏ i, (c (σ i) * (if ¬ OneRespects G (U (σ i)) S then 1 else 0)) := by
    intro σ
    rw [Finset.prod_mul_distrib]
    congr 1
    by_cases h : ∀ i, ¬ OneRespects G (U (σ i)) S
    · rw [if_pos h]; symm
      exact Finset.prod_eq_one (fun i _ => if_pos (h i))
    · rw [if_neg h]; push Not at h
      obtain ⟨i, hi⟩ := h
      symm; exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [if_neg (not_not.2 hi)])
  simp_rw [hprod]
  rw [← Fintype.prod_sum (fun (_ : Fin R) (j : Fin k) =>
    c j * (if ¬ OneRespects G (U j) S then (1 : ℝ) else 0))]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hp0 : 0 ≤ p := Finset.sum_nonneg (fun j _ => mul_nonneg (hc0 j) (by split_ifs <;> norm_num))
  have hp1 : p = 1 - ∑ j, c j * (if OneRespects G (U j) S then 1 else 0) := by
    rw [hp, ← hc1, eq_sub_iff_add_eq, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro j _
    split_ifs <;> simp_all
  have hle : p ≤ (∑ e ∈ G.enteringArcs S, w e) / L - 1 := by
    have := hres S hS; rw [hp1]; linarith
  exact pow_le_pow_left₀ hp0 hle R
