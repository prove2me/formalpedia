-- Prove2me | solution 1 for MetricTSPSublinear.discard_step
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T12:08:03.362353+00:00
-- url     : https://prove2.me/submissions/c5253b2d-cef9-4f5b-a033-aae37182bc1c

import Definitions.hex_40.hex_93.Def_MTSPR_MATH1

open scoped Classical

theorem solution {W : Type} [Fintype W] [DecidableEq W] (H : SimpleGraph W)
    (E : Finset W) (D : W → ℝ) (hD : ∀ e, 0 ≤ D e) (B εU : ℝ) (hεU : 0 < εU)
    (hsum : ∑ e ∈ E, D e ≤ B) :
    ((E.filter (fun e => B / εU < D e)).card : ℝ) ≤ εU ∧
    (GraphMatching.matchingNumber H : ℝ) ≤
      (GraphMatching.matchingNumber (MTSPPL.delVerts H (E.filter (fun e => B / εU < D e))) : ℝ) + εU := by
  set X := E.filter (fun e => B / εU < D e) with hX
  have hcard : (X.card : ℝ) ≤ εU := by
    have hsub : ∑ e ∈ X, D e ≤ ∑ e ∈ E, D e :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun e _ _ => hD e)
    have hlow : (X.card : ℝ) * (B / εU) ≤ ∑ e ∈ X, D e := by
      have := Finset.card_nsmul_le_sum X D (B / εU) (fun e he => ((Finset.mem_filter.mp he).2).le)
      simpa [nsmul_eq_mul] using this
    rcases lt_or_ge 0 B with hB | hB
    · have h1 : (X.card : ℝ) * (B / εU) ≤ B := by linarith
      have h2 : (X.card : ℝ) * B ≤ B * εU := by
        have := mul_le_mul_of_nonneg_right h1 hεU.le
        rwa [mul_assoc, div_mul_cancel₀ _ hεU.ne', mul_comm B εU, mul_comm εU B] at this
      nlinarith
    · have hE0 : ∀ e ∈ E, D e = 0 := by
        have hs0 : ∑ e ∈ E, D e = 0 :=
          le_antisymm (hsum.trans hB) (Finset.sum_nonneg fun e _ => hD e)
        exact (Finset.sum_eq_zero_iff_of_nonneg fun e _ => hD e).mp hs0
      have hXe : X = ∅ := by
        refine Finset.filter_eq_empty_iff.mpr fun e he h => ?_
        have hB0 : B = 0 := le_antisymm hB ((Finset.sum_nonneg fun e _ => hD e).trans hsum)
        rw [hE0 e he, hB0, zero_div] at h
        exact lt_irrefl _ h
      rw [hXe]; simp [hεU.le]
  refine ⟨hcard, ?_⟩
  have h := MTSPPL.matchingNumber_delVerts H X
  have h' : (GraphMatching.matchingNumber H : ℝ) ≤
      (GraphMatching.matchingNumber (MTSPPL.delVerts H X) : ℝ) + X.card := by exact_mod_cast h
  linarith
