-- Prove2me | solution 1 for Mata2024.Bridges.occupationOuterIntegrable
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T19:47:17.120449+00:00
-- url     : https://prove2.me/submissions/6fbb0777-22de-4949-b072-4f3b591d2f70

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Theorems.hex_ca.hex_53.Thm_Mata2024_Bridges_occupationProductRealBounded
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (α : ℝ) (hα : 0 < α) (Y : ℝ≥0 → Ω → ℝ) (Z : Ω×ℝ→ℝ)
    (T T' : Ω → WithTop ℝ≥0) (f : ℝ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hf : Measurable f) (hfC : ∀ y, ‖f y‖ ≤ C)
    (hY : Measurable Z) (hT : Measurable (fun ω => (T' ω : ℝ≥0∞)))
    (he : ∀ᵐ ω ∂P, (∀ t : ℝ, Y t.toNNReal ω = Z (ω,t)) ∧ T ω=T' ω) :
    Integrable (fun ω => ∫ t in Ici (0:ℝ), if (t.toNNReal:WithTop ℝ≥0)<T ω
      then Real.exp (-α*t)*f (Y t.toNNReal ω) else 0) P := by
  obtain ⟨_,hI,_,_⟩ := Mata2024.Bridges.occupationProductRealBounded P α hα
    Y Z T T' f C hC hf hfC hY hT he
  refine hI.integral_prod_left.congr ?_
  filter_upwards [he] with ω ho
  apply setIntegral_congr_fun measurableSet_Ici
  intro t _
  simp only [ho.1,ho.2]
