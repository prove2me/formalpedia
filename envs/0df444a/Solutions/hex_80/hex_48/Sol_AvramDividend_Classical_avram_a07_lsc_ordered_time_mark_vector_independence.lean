-- Prove2me | solution 1 for AvramDividend.Classical.avram_a07_lsc_ordered_time_mark_vector_independence
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T15:06:50.347148+00:00
-- url     : https://prove2.me/submissions/a4763286-3fe5-4f1d-9f59-3a7af228db6f

import Theorems.hex_60.hex_ce.Thm_AvramDividend_Classical_avram_a28_original_physical_Borel_cell_count_filtration_measurable_20261116
import Theorems.hex_07.hex_70.Thm_AvramDividend_Classical_avram_a27_finite_chronological_prefix_independence_implies_mutual_independence_20261116
import Theorems.hex_da.hex_95.Thm_AvramDividend_Classical_avram_bridge20261123_A77_original_finite_mark_vector_future_independent_past
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Mathlib.Probability.Independence.Basic
open MeasureTheory ProbabilityTheory Set AvramDividend.Classical
open scoped NNReal ENNReal
noncomputable section

/-- All marked count vectors on successive deterministic time cells are independent. -/
theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (n m : ℕ) (a : ℕ → ℝ≥0) (ha : Monotone a)
    (B : Fin m → Set ℝ) (hB : ∀ j, MeasurableSet (B j)) :
    let NX : Ω → Measure (ℝ≥0 × ℝ) := fun ω =>
      ((Measure.count.restrict {u : ℝ≥0 |
        0 < u ∧ X.X u ω - Function.leftLim (fun v : ℝ≥0 => X.X v ω) u ≠ 0}).map
        (fun u : ℝ≥0 => (u, X.X u ω -
          Function.leftLim (fun v : ℝ≥0 => X.X v ω) u)))
    iIndepFun (fun i : Fin n => fun ω j => NX ω (Ioc (a i.val) (a (i.val+1)) ×ˢ B j)) P := by
  let : IsProbabilityMeasure P := X.isProbability
  let NX : Ω → Measure (ℝ≥0 × ℝ) := fun ω =>
    ((Measure.count.restrict {u : ℝ≥0 |
      0 < u ∧ X.X u ω - Function.leftLim (fun v : ℝ≥0 => X.X v ω) u ≠ 0}).map
      (fun u : ℝ≥0 => (u, X.X u ω -
        Function.leftLim (fun v : ℝ≥0 => X.X v ω) u)))
  let Y : ℕ → Ω → (Fin m → ℝ≥0∞) := fun i ω j => NX ω (Ioc (a i) (a (i+1)) ×ˢ B j)
  change iIndepFun (fun i : Fin n => Y i.val) P
  have hAdapt (i : ℕ) : Measurable[𝓕 (a (i+1))] (Y i) := by
    have hCoords (j : Fin m) : Measurable[𝓕 (a (i+1))] (fun ω => Y i ω j) :=
      avram_a28_original_physical_Borel_cell_count_filtration_measurable_20261116
        X (a i) (a (i+1)) (B j) (hB j)
    letI : MeasurableSpace Ω := 𝓕 (a (i+1))
    exact measurable_pi_lambda _ hCoords
  apply avram_a27_finite_chronological_prefix_independence_implies_mutual_independence_20261116
    P n Y
  · intro i hi
    exact (hAdapt i).mono (𝓕.le _) le_rfl
  · intro k hk
    have hPast : Measurable[𝓕 (a k)] (fun ω => fun i : Fin k => Y i.val ω) := by
      have hCoords (i : Fin k) : Measurable[𝓕 (a k)] (Y i.val) :=
        (hAdapt i.val).mono (𝓕.mono (ha (Nat.succ_le_iff.mpr i.isLt))) le_rfl
      letI : MeasurableSpace Ω := 𝓕 (a k)
      exact measurable_pi_lambda _ hCoords
    have hInd := avram_bridge20261123_A77_original_finite_mark_vector_future_independent_past
      X (a k) (a (k+1)-a k) m B hB _ hPast
    have heq : a k + (a (k+1)-a k) = a (k+1) :=
      add_tsub_cancel_of_le (ha (Nat.le_succ k))
    simpa only [Y,NX,heq] using hInd
