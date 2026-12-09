-- Prove2me | solution 1 for Noba2021.Bridges.stieltjesLowerPureJumpOnCompact
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T21:43:21.617024+00:00
-- url     : https://prove2.me/submissions/e2a5af41-333c-4ffd-be68-5382f98b6322

import Theorems.hex_2b.hex_30.Thm_Noba2021_Bridges_truncatedLowerRegulatorAtomicDomination
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
set_option autoImplicit false

theorem solution (A B : StieltjesFunction ℝ) (D : Measure ℝ) [IsFiniteMeasure D]
    (T : ℝ) (hT : 0 ≤ T) (hSing : B.measure ⟂ₘ A.measure)
    (hDrop : ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T →
       B t-B s ≤ (D (Ioc s t)).toReal+A t-A s)
    (S : Set ℝ) (hS : S.Countable) (hD : D Sᶜ=0) :
    (B.measure.restrict (Ioc 0 T)) Sᶜ=0 := by
  let R := B.measure
  let L := A.measure
  letI : IsFiniteMeasure (R.restrict (Ioc 0 T)) := ⟨by
    simp [R,Measure.restrict_apply_univ,StieltjesFunction.measure_Ioc]⟩
  letI : IsFiniteMeasure (L.restrict (Ioc 0 T)) := ⟨by
    simp [L,Measure.restrict_apply_univ,StieltjesFunction.measure_Ioc]⟩
  have H (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
      R (Ioc s t) ≤ D (Ioc s t)+L (Ioc s t) := by
    have H := hDrop s t hs hst ht
    unfold R L
    rw [B.measure_Ioc,A.measure_Ioc,← ENNReal.ofReal_toReal (measure_ne_top D (Ioc s t)),
      ← ENNReal.ofReal_add ENNReal.toReal_nonneg (sub_nonneg.mpr (A.mono hst))]
    apply ENNReal.ofReal_le_ofReal
    convert H using 1
    ring
  have hh := Noba2021.Bridges.truncatedLowerRegulatorAtomicDomination R L D T hT hSing H
  exact le_antisymm ((hh Sᶜ).trans_eq hD) bot_le
