-- Prove2me | solution 1 for MetricTSPSublinear.lemma_9_1_markov_step
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T12:24:50.745604+00:00
-- url     : https://prove2.me/submissions/516dff42-50d3-4173-9f31-08573998b30b

import Mathlib

theorem solution {Ω : Type} [Fintype Ω] [Nonempty Ω] (X : Ω → ℝ) (M c : ℝ)
    (hM : 0 ≤ M) (hc : 0 ≤ c) (hX : ∀ ω, X ω ≤ M)
    (havg : (1 - c) * M ≤ (∑ ω, X ω) / Fintype.card Ω) :
    ((Finset.univ.filter (fun ω => X ω < 3 * M / 4)).card : ℝ) ≤ 4 * c * Fintype.card Ω := by
  set B := Finset.univ.filter (fun ω => X ω < 3 * M / 4) with hB
  have hN : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  -- expectation of the nonnegative deficit M - X
  have hdef : ∑ ω, (M - X ω) ≤ c * M * Fintype.card Ω := by
    have h1 : (1 - c) * M * Fintype.card Ω ≤ ∑ ω, X ω := by
      have := (le_div_iff₀ hN).mp havg; linarith
    have h2 : ∑ ω, (M - X ω) = M * Fintype.card Ω - ∑ ω, X ω := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
    rw [h2]; nlinarith
  have hlow : (B.card : ℝ) * (M / 4) ≤ ∑ ω, (M - X ω) := by
    have hsub : ∑ ω ∈ B, (M - X ω) ≤ ∑ ω, (M - X ω) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun ω _ _ => by linarith [hX ω])
    have hB' : (B.card : ℝ) * (M / 4) ≤ ∑ ω ∈ B, (M - X ω) := by
      have := Finset.card_nsmul_le_sum B (fun ω => M - X ω) (M / 4) (fun ω hω => by
        have := (Finset.mem_filter.mp hω).2; linarith)
      simpa [nsmul_eq_mul] using this
    linarith
  rcases eq_or_lt_of_le hM with h0 | hpos
  · -- M = 0: X ≤ 0 and avg X ≥ 0 force X = 0, so no ω has X ω < 0
    subst h0
    have hsum0 : ∑ ω, (0 - X ω) = 0 := by
      refine le_antisymm (by simpa using hdef) (Finset.sum_nonneg fun ω _ => by linarith [hX ω])
    have hall : ∀ ω, X ω = 0 := by
      intro ω
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun ω _ => by linarith [hX ω])).mp hsum0 ω
        (Finset.mem_univ _)
      linarith
    have hBe : B = ∅ := Finset.filter_eq_empty_iff.mpr fun ω _ h => by rw [hall ω] at h; norm_num at h
    rw [hBe]; simp; positivity
  · have := hlow.trans hdef
    nlinarith
