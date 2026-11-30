-- Prove2me | solution 1 for MinimaxAltRegret.Main.continuous_density_regret_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T15:08:51.32085+00:00
-- url     : https://prove2.me/submissions/7f3ae858-b964-49f6-9489-73039ac7e2e2

import Theorems.hex_ab.hex_52.Thm_MinimaxAltRegret_Main_lemma_4_4
import Theorems.hex_c1.hex_ea.Thm_MinimaxAltRegret_Main_lemma_4_5

noncomputable section

open MeasureTheory
open scoped BigOperators ENNReal

namespace MinimaxAltRegret.Main

lemma C_vol_pos {d : ℕ} {X : Set (Point d)} (hX : convexBody X) :
    0 < (volume X).toReal := by
  obtain ⟨hc, _, hi⟩ := hX
  have h1 : volume X ≠ ⊤ := hc.measure_lt_top.ne
  have h2 : 0 < volume X := by
    obtain ⟨x, hx⟩ := hi
    have := (isOpen_interior).measure_pos (μ := volume) ⟨x, hx⟩
    exact lt_of_lt_of_le this (measure_mono interior_subset)
  exact ENNReal.toReal_pos h2.ne' h1

lemma C_U_zero {d : ℕ} {X : Set (Point d)} (R : Point d → ℝ) :
    continuousU X (1/10) R 0 = continuousF X (1/10) R := by
  simp [continuousU, continuousVariance, continuousMean]

lemma C_F_zero {d : ℕ} {X : Set (Point d)} (hX : convexBody X) :
    continuousF X (1/10) (fun _ => (0:ℝ)) = 0 := by
  have hv := C_vol_pos hX
  simp only [continuousF, mul_zero, Real.exp_zero, integral_const, smul_eq_mul, mul_one,
    bodyMeasure]
  rw [Measure.real_def, Measure.restrict_apply_univ, div_self hv.ne', Real.log_one, zero_div]

theorem C_density_bound (d T : ℕ) (hd : 0 < d) (hT : 0 < T)
    (X : Set (Point d)) (hX : convexBody X) (f : ℕ → Point d → ℝ)
    (hf : convexLosses X T f) (u : Point d) (hu : u ∈ X)
    (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) :
    (∑ t ∈ Finset.range (T+1), ∫ x, continuousDensity X T f t x *
        (continuousPrevious T f t x + continuousPadded T f t x) ∂bodyMeasure X) -
      2 * ∑ t ∈ Finset.range T, f t u ≤
      4*(T : ℝ)*δ + 10*(d : ℝ)*Real.log (1/δ) := by
  set V : ℕ → ℝ := fun t => continuousU X (1/10) (continuousScore T f t)
    (continuousPrevious T f t) with hV
  have step : ∀ t ∈ Finset.range (T+1), (∫ x, continuousDensity X T f t x *
        (continuousPrevious T f t x + continuousPadded T f t x) ∂bodyMeasure X)
        ≤ V t - V (t+1) := by
    intro t ht
    have := lemma_4_4 d T hd hT X hX f hf t (Nat.lt_succ_iff.mp (Finset.mem_range.mp ht))
    simpa [hV, continuousPrevious] using this
  have hsum := Finset.sum_le_sum step
  rw [Finset.sum_range_sub'] at hsum
  have hV0 : V 0 = 0 := by
    simp only [hV]
    have e1 : continuousScore T f 0 = fun _ => (0:ℝ) := by
      funext x; simp [continuousScore]
    have e2 : continuousPrevious T f 0 = 0 := rfl
    rw [e1, e2, C_U_zero, C_F_zero hX]
  have hVT : V (T+1) = continuousF X (1/10) (continuousScore T f (T+1)) := by
    simp only [hV]
    have e2 : continuousPrevious T f (T+1) = 0 := by
      simp [continuousPrevious, continuousPadded]
    rw [e2, C_U_zero]
  have h45 := lemma_4_5 d T hd hT X hX f hf u hu δ hδ hδ1
  have hscore : continuousScore T f (T+1) u = -2 * ∑ t ∈ Finset.range T, f t u := by
    simp only [continuousScore, Finset.sum_add_distrib]
    rw [Finset.sum_range_succ' (fun s => continuousPrevious T f s u),
      Finset.sum_range_succ (fun s => continuousPadded T f s u)]
    have h1 : ∀ s ∈ Finset.range T, continuousPadded T f s u = f s u := by
      intro s hs; simp [continuousPadded, Finset.mem_range.mp hs]
    have h2 : ∀ s ∈ Finset.range T, continuousPrevious T f (s+1) u = f s u := by
      intro s hs; simp [continuousPrevious, continuousPadded, Finset.mem_range.mp hs]
    rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2]
    simp [continuousPrevious, continuousPadded]
    ring
  rw [hV0, hVT] at hsum
  rw [hscore] at h45
  have : ((d : ℝ)/(1/10)) = 10 * d := by ring
  rw [this] at h45
  linarith

end MinimaxAltRegret.Main

open MinimaxAltRegret.Main in
theorem solution (d T : ℕ) (hd : 0 < d) (hT : 0 < T)
    (X : Set (Point d)) (hX : convexBody X) (f : ℕ → Point d → ℝ)
    (hf : convexLosses X T f) (u : Point d) (hu : u ∈ X)
    (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) :
    (∑ t ∈ Finset.range (T+1), ∫ x, continuousDensity X T f t x *
        (continuousPrevious T f t x + continuousPadded T f t x) ∂bodyMeasure X) -
      2 * ∑ t ∈ Finset.range T, f t u ≤
      4*(T : ℝ)*δ + 10*(d : ℝ)*Real.log (1/δ) :=
  C_density_bound d T hd hT X hX f hf u hu δ hδ hδ1
