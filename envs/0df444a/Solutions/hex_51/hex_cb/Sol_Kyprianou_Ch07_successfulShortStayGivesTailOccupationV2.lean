-- Prove2me | solution 1 for Kyprianou.Ch07.successfulShortStayGivesTailOccupationV2
-- status  : ACCEPTED   (prove)
-- author  : @ducloc
-- created : 2026-12-04T13:22:14.332359+00:00
-- url     : https://prove2.me/submissions/beaca91c-5148-403c-a20d-9ba2f1d8e755

import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
open MeasureTheory Filter Set
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution (f : NNReal → ℝ) (T s δ : NNReal) (hs : T ≤ s)
    (a b : ℝ) (hcenter : |f s| < a)
    (hstay : ∀ u < δ, |f (s + u) - f s| ≤ b - a) :
    (δ : ENNReal) ≤ ∫⁻ t : ℝ in Ici (T : ℝ),
      if |f t.toNNReal| < b then 1 else 0 := by
  -- on [s, s+δ) the integrand is identically 1
  have hpoint : ∀ t : ℝ, t ∈ Set.Ico (s : ℝ) ((s : ℝ) + (δ : ℝ)) →
      |f t.toNNReal| < b := by
    intro t ht
    rw [Set.mem_Ico] at ht
    obtain ⟨hts, htd⟩ := ht
    have ht0 : 0 ≤ t := le_trans s.2 hts
    have hu0 : 0 ≤ t - (s : ℝ) := by linarith
    let u : NNReal := ⟨t - (s : ℝ), hu0⟩
    have hu_val : (u : ℝ) = t - (s : ℝ) := rfl
    have hu_lt : u < δ := by
      rw [← NNReal.coe_lt_coe]
      rw [hu_val]
      linarith
    have hsu : ((s + u : NNReal) : ℝ) = t := by
      rw [NNReal.coe_add, hu_val]
      ring
    have htoNN : t.toNNReal = s + u := by
      rw [Real.toNNReal_of_nonneg ht0]
      exact Subtype.ext hsu.symm
    have hstay_u : |f (s + u) - f s| ≤ b - a := hstay u hu_lt
    have htri : |f (s + u)| ≤ |f s| + |f (s + u) - f s| := by
      have h := abs_add_le (f s) (f (s + u) - f s)
      rwa [show f s + (f (s + u) - f s) = f (s + u) by ring] at h
    rw [htoNN]
    linarith
  -- [s, s+δ) sits inside Ici T
  have hTs : (T : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have hsub : Set.Ico (s : ℝ) ((s : ℝ) + (δ : ℝ)) ⊆ Set.Ici (T : ℝ) := by
    intro t ht
    rw [Set.mem_Ico] at ht
    exact le_trans hTs ht.1
  -- the reference indicator integrates to δ
  have hleft : ∫⁻ t in Ici (T : ℝ),
      (Set.Ico (s : ℝ) ((s : ℝ) + (δ : ℝ))).indicator (1 : ℝ → ℝ≥0∞) t =
      (δ : ENNReal) := by
    rw [lintegral_indicator_one measurableSet_Ico]
    rw [Measure.restrict_apply measurableSet_Ico]
    rw [Set.inter_eq_self_of_subset_left hsub]
    rw [Real.volume_Ico]
    rw [add_sub_cancel_left]
    exact ENNReal.ofReal_coe_nnreal
  -- pointwise comparison of the two indicators
  have hmono : ∫⁻ t in Ici (T : ℝ),
      (Set.Ico (s : ℝ) ((s : ℝ) + (δ : ℝ))).indicator (1 : ℝ → ℝ≥0∞) t
      ≤ ∫⁻ t in Ici (T : ℝ), (if |f t.toNNReal| < b then 1 else 0) := by
    apply lintegral_mono
    intro t
    by_cases ht : t ∈ Set.Ico (s : ℝ) ((s : ℝ) + (δ : ℝ))
    · rw [Set.indicator_of_mem ht]
      simp [hpoint t ht]
    · rw [Set.indicator_of_notMem ht]
      exact zero_le
  calc (δ : ENNReal)
      = ∫⁻ t in Ici (T : ℝ),
          (Set.Ico (s : ℝ) ((s : ℝ) + (δ : ℝ))).indicator (1 : ℝ → ℝ≥0∞) t :=
        hleft.symm
    _ ≤ ∫⁻ t in Ici (T : ℝ), (if |f t.toNNReal| < b then 1 else 0) := hmono
