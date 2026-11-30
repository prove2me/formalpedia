-- Prove2me | solution 1 for MetricTSPSublinear.claim_8_13_accounting
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T17:55:26.946859+00:00
-- url     : https://prove2.me/submissions/c324ba19-de39-48ac-b051-a2d158959338

import Mathlib

theorem solution {ι : Type} [DecidableEq ι] (E F Bd O : Finset ι)
    (hF : F ⊆ E) (hBd : Bd ⊆ E) (hO : O ⊆ E)
    (hFBd : Disjoint F Bd) (hFO : Disjoint F O) (hBdO : Disjoint Bd O)
    (wT wU a : ι → ℝ) (hU : ∀ e, wU e ≤ wT e) (ha : ∀ e, a e ≤ wT e)
    (lam : ℝ) (hlam : 1 ≤ lam) (K : ℝ) (hK0 : 0 ≤ K)
    (hK : K ≤ ∑ e ∈ Bd, 2 * (wT e - wU e))
    (Aopt Adisc nσ : ℝ)
    (hopt : (1 - 1 / lam) * (∑ e ∈ F, min (a e) (wU e) - K) + ∑ e ∈ O, wU e ≤ Aopt)
    (hdisc : Aopt - nσ ≤ Adisc) :
    ∑ e ∈ O, wT e + (1 - 1 / lam) * ∑ e ∈ F, a e - 2 * ∑ e ∈ E, (wT e - wU e) - nσ ≤ Adisc := by
  set d : ι → ℝ := fun e => wT e - wU e with hd
  have hd0 : ∀ e, 0 ≤ d e := fun e => by simp only [hd]; linarith [hU e]
  -- clamping cost
  have hclamp : ∑ e ∈ F, a e - ∑ e ∈ F, d e ≤ ∑ e ∈ F, min (a e) (wU e) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun e _ => ?_
    simp only [hd]
    rcases le_total (a e) (wU e) with h | h
    · rw [min_eq_left h]; linarith [hU e]
    · rw [min_eq_right h]; linarith [ha e]
  -- outside H
  have hout : ∑ e ∈ O, wU e = ∑ e ∈ O, wT e - ∑ e ∈ O, d e := by
    rw [← Finset.sum_sub_distrib]; simp only [hd]; congr 1; ext e; ring
  -- disjoint classes
  have hclasses : ∑ e ∈ F, d e + ∑ e ∈ Bd, 2 * d e + ∑ e ∈ O, d e ≤ 2 * ∑ e ∈ E, d e := by
    have hu : ∑ e ∈ F ∪ Bd ∪ O, d e = ∑ e ∈ F, d e + ∑ e ∈ Bd, d e + ∑ e ∈ O, d e := by
      rw [Finset.sum_union (Finset.disjoint_union_left.2 ⟨hFO, hBdO⟩), Finset.sum_union hFBd]
    have hsub : ∑ e ∈ F ∪ Bd ∪ O, d e ≤ ∑ e ∈ E, d e :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.union_subset (Finset.union_subset hF hBd) hO)
        (fun e _ _ => hd0 e)
    have h0F : 0 ≤ ∑ e ∈ F, d e := Finset.sum_nonneg fun e _ => hd0 e
    have h0O : 0 ≤ ∑ e ∈ O, d e := Finset.sum_nonneg fun e _ => hd0 e
    rw [← Finset.mul_sum]
    linarith
  have hK' : K ≤ ∑ e ∈ Bd, 2 * d e := by simpa [hd] using hK
  -- scaling
  have hc0 : 0 ≤ 1 - 1 / lam := by
    have : 1 / lam ≤ 1 := by rw [div_le_one (by linarith)]; exact hlam
    linarith
  have hc1 : 1 - 1 / lam ≤ 1 := by
    have : 0 ≤ 1 / lam := by positivity
    linarith
  set X := ∑ e ∈ F, min (a e) (wU e)
  set C1 := ∑ e ∈ F, d e
  have hC1 : 0 ≤ C1 := Finset.sum_nonneg fun e _ => hd0 e
  have hscale : (1 - 1 / lam) * ∑ e ∈ F, a e - (C1 + K) ≤ (1 - 1 / lam) * (X - K) := by
    have h1 : (1 - 1 / lam) * (∑ e ∈ F, a e - C1 - K) ≤ (1 - 1 / lam) * (X - K) :=
      mul_le_mul_of_nonneg_left (by linarith) hc0
    have h2 : (1 - 1 / lam) * (C1 + K) ≤ C1 + K := by
      have := mul_le_mul_of_nonneg_right hc1 (by linarith : 0 ≤ C1 + K)
      linarith
    nlinarith
  have hE' : 2 * ∑ e ∈ E, (wT e - wU e) = 2 * ∑ e ∈ E, d e := rfl
  rw [hE']
  linarith
