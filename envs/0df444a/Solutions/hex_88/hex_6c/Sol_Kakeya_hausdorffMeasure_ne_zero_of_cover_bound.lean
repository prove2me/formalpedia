-- Prove2me | solution 1 for Kakeya.hausdorffMeasure_ne_zero_of_cover_bound
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T13:51:28.820022+00:00
-- url     : https://prove2.me/submissions/e77b50ad-2e55-464a-961b-c9788916a84a

/-
Kakeya/Hausdorff.lean

Layer C: from a quantitative covering bound for a Kakeya set to its Hausdorff dimension.

The quantitative core of the Córdoba route (in `Kakeya.Cover`) furnishes, for every `d < 2`, a
positive constant `c` such that *every* small-diameter countable cover of `E` satisfies
`∑ₙ (diam Uₙ) ^ d ≥ c`.  This file converts such a statement into `dimH E ≥ 2`, and relates the
`Fin 2 → ℝ` model used by the tube computation to the `Plane = EuclideanSpace ℝ (Fin 2)` model
of `Kakeya.Basic`.
-/

import Mathlib

open scoped MeasureTheory ENNReal NNReal Topology
open MeasureTheory Set Topology Metric

namespace Kakeya

/-! ### A covering bound implies a positive lower bound for the Hausdorff measure -/



end Kakeya


open scoped MeasureTheory ENNReal NNReal Topology
open MeasureTheory Set Topology Metric

open Kakeya

/-! ### A covering bound implies a positive lower bound for the Hausdorff measure -/



theorem solution {X : Type*} [EMetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {E : Set X} {d : ℝ} (hd : 0 < d) {c r : ℝ≥0∞}
    (hr : 0 < r) (hc : c ≠ 0)
    (h : ∀ t : ℕ → Set X, (∀ n, Metric.ediam (t n) ≤ r) → E ⊆ ⋃ n, t n →
      c ≤ ∑' n, (Metric.ediam (t n)) ^ d) :
    (MeasureTheory.Measure.hausdorffMeasure d) E ≠ 0 := by
  intro hzero
  rw [MeasureTheory.Measure.hausdorffMeasure_apply d E] at hzero
  have hCr : c ≤ ⨅ (t : ℕ → Set X), ⨅ (_ : E ⊆ ⋃ n, t n),
      ⨅ (_ : ∀ n, Metric.ediam (t n) ≤ r),
        ∑' n, ⨆ _ : (t n).Nonempty, Metric.ediam (t n) ^ d := by
    refine le_iInf fun t => le_iInf fun ht => le_iInf fun hr' => ?_
    refine le_trans (h t hr' ht) (ENNReal.tsum_le_tsum fun n => ?_)
    by_cases hn : (t n).Nonempty
    · rw [iSup_pos hn]
    · have hne : t n = ∅ := not_nonempty_iff_eq_empty.mp hn
      rw [hne, Metric.ediam_empty, ENNReal.zero_rpow_of_pos hd]
      exact bot_le
  have hle : (⨅ (t : ℕ → Set X), ⨅ (_ : E ⊆ ⋃ n, t n),
      ⨅ (_ : ∀ n, Metric.ediam (t n) ≤ r),
        ∑' n, ⨆ _ : (t n).Nonempty, Metric.ediam (t n) ^ d) ≤ 0 := by
    rw [← hzero]
    exact le_iSup_of_le r (le_iSup_of_le hr le_rfl)
  exact hc (le_zero_iff.mp (hCr.trans hle))
