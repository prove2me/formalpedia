-- Prove2me | solution 1 for condExpExceptCoord_expectation
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:55:11.027841+00:00
-- url     : https://prove2.me/submissions/f2a23d1b-3811-47d7-8a9d-920b689a57cc

import Mathlib.Probability.Moments.Variance
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Definitions.hex_5b.hex_55.Def_SLT_EfronStein
import Theorems.hex_ac.hex_0f.Thm_map_update_prod_pi
import Theorems.hex_65.hex_01.Thm_integral_update_eq_integral

set_option autoImplicit false
open MeasureTheory ProbabilityTheory
variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
variable {μs : Fin n → Measure Ω} [∀ i, IsProbabilityMeasure (μs i)]
local notation "μˢ" => Measure.pi μs
variable (i : Fin n) (f : (Fin n → Ω) → ℝ)
theorem _root_.solution (hf : Integrable f μˢ) :
    ∫ x, condExpExceptCoord (μs := μs) i f x ∂μˢ = ∫ x, f x ∂μˢ := by
  simp only [condExpExceptCoord]
  rw [integral_integral_swap]
  exact integral_update_eq_integral i f hf
  · have hmp : MeasurePreserving (fun p : (Fin n → Ω) × Ω => Function.update p.1 i p.2)
               (μˢ.prod (μs i)) μˢ := by
      constructor
      · exact measurable_update' (a := i)
      · have hg : Measurable (fun q : Ω × (Fin n → Ω) => Function.update q.2 i q.1) :=
          (measurable_update' (a := i)).comp measurable_swap
        calc Measure.map (fun p : (Fin n → Ω) × Ω => Function.update p.1 i p.2) (μˢ.prod (μs i))
          _ = Measure.map (fun q : Ω × (Fin n → Ω) => Function.update q.2 i q.1)
              (Measure.map Prod.swap (μˢ.prod (μs i))) := (Measure.map_map hg measurable_swap).symm
          _ = Measure.map (fun q : Ω × (Fin n → Ω) => Function.update q.2 i q.1) ((μs i).prod μˢ) := by
              rw [Measure.prod_swap]
          _ = μˢ := map_update_prod_pi i
    exact hmp.integrable_comp hf.aestronglyMeasurable |>.mpr hf
