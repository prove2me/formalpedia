-- Prove2me | solution 1 for MindUploadingTheory.conditional_revision_error_budget
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-13T02:11:22.020681+00:00
-- url     : https://prove2.me/submissions/08618004-29a9-4851-855d-7cadf0a5dab9

import Definitions.hex_66.hex_b0.Def_MUT_SequentialCertificates
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

open MeasureTheory ProbabilityTheory
open scoped BigOperators

theorem solution
    {Omega : Type} [m : MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P] (F : Filtration ℕ m)
    (bad : ℕ → Set Omega) (budget : ℕ → ℝ) (alpha : ℝ)
    (hbad : ∀ v, MeasurableSet (bad v))
    (hb : ∀ v, 0 ≤ budget v) (hs : Summable budget)
    (htotal : (∑' v, budget v) ≤ alpha)
    (hconditional : ∀ v, ∀ᵐ w ∂P,
      P[(bad v).indicator (fun _ => (1:ℝ)) | F v] w ≤ budget v) :
    P.real {w | ∃ v : ℕ, w ∈ bad v} ≤ alpha := by
  have hV (v : ℕ) : P.real (bad v) ≤ budget v := by
    have h := integral_mono_ae integrable_condExp (integrable_const (budget v)) (hconditional v)
    rw [integral_condExp (F.le v)] at h
    have hI : (∫ x, (bad v).indicator (fun _ => (1 : ℝ)) x ∂P) = P.real (bad v) :=
      integral_indicator_one (hbad v)
    rw [hI, integral_const] at h
    simpa using h
  have hNN : 0 ≤ alpha := (tsum_nonneg hb).trans htotal
  have hU : P (⋃ v, bad v) ≤ ENNReal.ofReal alpha := by
    calc
      _ ≤ ∑' v, P (bad v) := measure_iUnion_le _
      _ ≤ ∑' v, ENNReal.ofReal (budget v) := by
        apply ENNReal.tsum_le_tsum
        intro v
        simpa only [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top P (bad v))]
          using ENNReal.ofReal_le_ofReal (hV v)
      _ = ENNReal.ofReal (∑' v, budget v) := (ENNReal.ofReal_tsum_of_nonneg hb hs).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal htotal
  have he : {w | ∃ v : ℕ, w ∈ bad v} = ⋃ v, bad v := by ext w; simp
  rw [he, measureReal_def]
  simpa only [ENNReal.toReal_ofReal hNN] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hU
