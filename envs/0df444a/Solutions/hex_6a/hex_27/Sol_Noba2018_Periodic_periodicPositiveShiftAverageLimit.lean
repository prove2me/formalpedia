-- Prove2me | solution 1 for Noba2018.Periodic.periodicPositiveShiftAverageLimit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T20:24:02.658318+00:00
-- url     : https://prove2.me/submissions/636b9652-ceea-469e-925e-e0117216a21c

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
open MeasureTheory Set Filter
open scoped Topology
noncomputable section
set_option autoImplicit false

theorem solution (f : ℝ → ℝ) (hf : Measurable f) (hC : ContinuousOn f (Ici 0))
    (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n) (hLim : Tendsto ε atTop (𝓝 0))
    (μ : ℕ → Measure ℝ) (hprob : ∀ n, IsProbabilityMeasure (μ n))
    (hμ : ∀ n, ∀ᵐ s ∂μ n, s ∈ Icc (ε n) (2*ε n))
    (x : ℝ) (hx : 0 ≤ x) :
    Tendsto (fun n => ∫ s, f (x+s) ∂μ n) atTop (𝓝 (f x)) := by
  refine Metric.tendsto_nhds.2 fun η hη => ?_
  obtain ⟨δ,hδ,he⟩ := Metric.continuousWithinAt_iff.mp (hC x hx) (η/2) (by linarith)
  have ht : ∀ᶠ n in atTop, 2*ε n < δ :=
    (hLim.const_mul 2) (Iio_mem_nhds (show 2*(0:ℝ) < δ by simpa using hδ))
  filter_upwards [ht] with n hn
  letI : IsProbabilityMeasure (μ n) := hprob n
  have H (s : ℝ) (hs : s ∈ Icc (ε n) (2*ε n)) : ‖f (x+s)-f x‖ ≤ η/2 := by
    have hs0 : 0 ≤ s := (hε n).le.trans hs.1
    have hd : dist (x+s) x < δ := by
      rw [Real.dist_eq,add_sub_cancel_left,abs_of_nonneg hs0]
      exact hs.2.trans_lt hn
    simpa only [Real.norm_eq_abs,Real.dist_eq] using (he (add_nonneg hx hs0) hd).le
  have hI : Integrable (fun s => f (x+s)-f x) (μ n) :=
    Integrable.of_bound (((hf.comp (measurable_const.add measurable_id)).sub measurable_const).aestronglyMeasurable)
      (η/2) ((hμ n).mono H)
  have hF : Integrable (fun s => f (x+s)) (μ n) := by
    have e : (fun s => f (x+s)-f x) + (fun _ : ℝ => f x) = fun s => f (x+s) := by
      funext s
      simp only [Pi.add_apply,sub_add_cancel]
    rw [← e]
    exact hI.add (integrable_const (f x))
  have J := norm_integral_le_of_norm_le_const ((hμ n).mono H)
  have hJ : ‖(∫ s, f (x+s) ∂μ n)-f x‖ ≤ η/2 := by
    simpa only [integral_sub hF (integrable_const (f x)),integral_const,
      probReal_univ,one_smul,mul_one] using J
  simpa only [Real.norm_eq_abs,Real.dist_eq] using hJ.trans_lt (by linarith : η/2 < η)
