-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.finiteCashFromExtendingMasks
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T04:02:45.723763+00:00
-- url     : https://prove2.me/submissions/7ca3a523-cb25-4fd2-8ee1-366315f1f59b

import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Measure.Prod

open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (μ : Ω → Measure ℝ) (w : Ω → ℝ → ℝ≥0∞) (T : ℝ)
    (S : ℕ → Ω → Set ℝ)
    (hS : ∀ ω, Monotone (fun n => S n ω))
    (hExh : ∀ ω, ⋃ n, S n ω = Icc (0:ℝ) T)
    (hm : ∀ n, Measurable (fun ω => ∫⁻ t in S n ω,w ω t ∂μ ω))
    (V : ℝ≥0∞)
    (hb : ∀ n, (∫⁻ ω, ∫⁻ t in S n ω,w ω t ∂μ ω ∂P) ≤ V) :
    (∫⁻ ω, ∫⁻ t in Icc (0:ℝ) T,w ω t ∂μ ω ∂P) ≤ V := by
  have he (ω : Ω) : (∫⁻ t in Icc (0:ℝ) T,w ω t ∂μ ω) =
      ⨆ n, ∫⁻ t in S n ω,w ω t ∂μ ω := by
    rw [← hExh ω,setLIntegral_iUnion_of_directed _ (hS ω).directed_le]
  simp_rw [he]
  rw [lintegral_iSup hm (fun a b hab ω => lintegral_mono' (Measure.restrict_mono (hS ω hab) le_rfl) le_rfl)]
  exact iSup_le hb
