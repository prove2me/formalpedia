-- Prove2me | solution 1 for MetricTSPSublinear.claim_9_5_contributions
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T12:09:09.529059+00:00
-- url     : https://prove2.me/submissions/e8e63d0a-1879-4b62-a9d0-fef4f93fed78

import Mathlib

theorem solution {V ι : Type} [Fintype V] [DecidableEq V] [Fintype ι]
    (frag : ι → Finset V) (hdisj : ∀ F G, F ≠ G → Disjoint (frag F) (frag G))
    (w : V → ℝ) (hw : ∀ v, 0 ≤ w v) (a : ι → ℝ) (ha0 : ∀ F, 0 ≤ a F)
    (haw : ∀ F, a F ≤ ∑ v ∈ frag F, w v) :
    (∑ v, ∑ F, (if v ∈ frag F then w v / (∑ u ∈ frag F, w u) * a F else 0)) = ∑ F, a F ∧
    ∀ v, 0 ≤ ∑ F, (if v ∈ frag F then w v / (∑ u ∈ frag F, w u) * a F else 0) ∧
      ∑ F, (if v ∈ frag F then w v / (∑ u ∈ frag F, w u) * a F else 0) ≤ w v := by
  have hfrag : ∀ F, ∑ v ∈ frag F, w v / (∑ u ∈ frag F, w u) * a F = a F := by
    intro F
    rw [← Finset.sum_mul, ← Finset.sum_div]
    rcases eq_or_lt_of_le (Finset.sum_nonneg fun v (_ : v ∈ frag F) => hw v) with h0 | hpos
    · have : a F = 0 := le_antisymm (h0 ▸ haw F) (ha0 F)
      rw [this, mul_zero]
    · rw [div_self hpos.ne', one_mul]
  -- at most one fragment contains v
  have huniq : ∀ v F G, v ∈ frag F → v ∈ frag G → F = G := by
    intro v F G hF hG
    by_contra hne
    exact Finset.disjoint_left.mp (hdisj F G hne) hF hG
  have hsingle : ∀ v, ∀ F, v ∈ frag F →
      ∑ G, (if v ∈ frag G then w v / (∑ u ∈ frag G, w u) * a G else 0) =
        w v / (∑ u ∈ frag F, w u) * a F := by
    intro v F hF
    rw [Finset.sum_eq_single F]
    · rw [if_pos hF]
    · intro G _ hGF
      rw [if_neg]
      intro hG; exact hGF (huniq v G F hG hF)
    · intro h; exact absurd (Finset.mem_univ F) h
  have hnone : ∀ v, (∀ F, v ∉ frag F) →
      ∑ G, (if v ∈ frag G then w v / (∑ u ∈ frag G, w u) * a G else 0) = 0 := by
    intro v hv
    exact Finset.sum_eq_zero fun G _ => if_neg (hv G)
  refine ⟨?_, fun v => ?_⟩
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun F _ => ?_
    rw [← Finset.sum_filter]
    have e : Finset.univ.filter (fun v => v ∈ frag F) = frag F := by ext v; simp
    rw [e]; exact hfrag F
  · by_cases hv : ∃ F, v ∈ frag F
    · obtain ⟨F, hF⟩ := hv
      rw [hsingle v F hF]
      have hS : w v ≤ ∑ u ∈ frag F, w u :=
        Finset.single_le_sum (f := w) (fun u _ => hw u) hF
      have hwv := hw v
      rcases eq_or_lt_of_le ((hw v).trans hS) with h0 | hpos
      · rw [← h0, div_zero, zero_mul]; exact ⟨le_rfl, hwv⟩
      · refine ⟨mul_nonneg (div_nonneg hwv hpos.le) (ha0 F), ?_⟩
        have : a F / (∑ u ∈ frag F, w u) ≤ 1 := (div_le_one hpos).mpr (haw F)
        calc w v / (∑ u ∈ frag F, w u) * a F = w v * (a F / (∑ u ∈ frag F, w u)) := by ring
          _ ≤ w v * 1 := mul_le_mul_of_nonneg_left this hwv
          _ = w v := mul_one _
    · push Not at hv
      rw [hnone v hv]; exact ⟨le_rfl, hw v⟩
