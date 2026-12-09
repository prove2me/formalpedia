-- Prove2me | solution 1 for Noba2021.Bridges.finiteCashHorizonMeasurableOnPositiveTime
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T20:10:37.979736+00:00
-- url     : https://prove2.me/submissions/54fac916-6120-42e2-b441-6a191fe1aa77

import Theorems.hex_f4.hex_13.Thm_Noba2021_Bridges_cashHorizonMeasurable
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution {Ω : Type} [MeasurableSpace Ω] (A : ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (hm : ∀ t, Measurable (A t))
    (hreg : ∀ᵐ ω ∂P, Monotone (fun t => A t ω) ∧ 0 ≤ A 0 ω ∧
      ∀ t, ContinuousWithinAt (fun s => A s ω) (Ici t) t)
    (hSupport : ∀ᵐ ω ∂P,pathMeasure (fun t => A t ω) (Ici (0:ℝ))ᶜ=0)
    (T q : ℝ) :
    AEMeasurable (fun ω => ∫⁻ s in Icc (0:ℝ) T,ENNReal.ofReal (Real.exp (-q*s))
      ∂pathMeasure (fun t => A t ω)) P := by
  apply (Noba2021.Bridges.cashHorizonMeasurable A P hm hreg T q).congr
  filter_upwards [hSupport] with ω ho
  have H : ∀ᵐ t ∂pathMeasure (fun u => A u ω),t∈Ici (0:ℝ) := ae_iff.mpr ho
  have he : Iic T =ᵐ[pathMeasure (fun u => A u ω)] Icc (0:ℝ) T := by
    filter_upwards [H] with t ht
    apply propext
    exact ⟨fun h => ⟨ht,h⟩,fun h => h.2⟩
  rw [Measure.restrict_congr_set he]
