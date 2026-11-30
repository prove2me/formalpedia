-- Prove2me | solution 1 for RecoveryStorage3SUM.Tradeoff.prep_success_union
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T17:54:29.730667+00:00
-- url     : https://prove2.me/submissions/6fe1d2a7-b150-4bf8-ad84-d5ab1eaed7a4

import Mathlib

set_option autoImplicit false

open MeasureTheory

theorem solution {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Heavy Load Inv Rec : Set Ω) (hH : MeasurableSet Heavy) (hL : MeasurableSet Load)
    (hI : MeasurableSet Inv) (hR : MeasurableSet Rec) (e1 e2 e3 e4 : ℝ)
    (h1 : μ.real Heavy ≤ e1) (h2 : μ.real Load ≤ e2) (h3 : μ.real Inv ≤ e3)
    (h4 : μ.real Rec ≤ e4) :
    1 - (e1 + e2 + e3 + e4) ≤ μ.real (Heavyᶜ ∩ Loadᶜ ∩ Invᶜ ∩ Recᶜ) := by
  have hu : μ.real (Heavy ∪ Load ∪ Inv ∪ Rec) ≤ e1 + e2 + e3 + e4 := by
    calc μ.real (Heavy ∪ Load ∪ Inv ∪ Rec)
        ≤ μ.real (Heavy ∪ Load ∪ Inv) + μ.real Rec := measureReal_union_le _ _
      _ ≤ (μ.real (Heavy ∪ Load) + μ.real Inv) + μ.real Rec := by
          gcongr; exact measureReal_union_le _ _
      _ ≤ ((μ.real Heavy + μ.real Load) + μ.real Inv) + μ.real Rec := by
          gcongr; exact measureReal_union_le _ _
      _ ≤ e1 + e2 + e3 + e4 := by linarith
  have hc : Heavyᶜ ∩ Loadᶜ ∩ Invᶜ ∩ Recᶜ = (Heavy ∪ Load ∪ Inv ∪ Rec)ᶜ := by
    simp only [Set.compl_union]
  rw [hc, probReal_compl_eq_one_sub (((hH.union hL).union hI).union hR)]
  linarith
