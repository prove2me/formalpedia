-- Prove2me | solution 1 for integral_update_eq_integral
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:54:29.20531+00:00
-- url     : https://prove2.me/submissions/ca885480-6e61-4c9e-9433-1641a3a6e971

import Mathlib.Probability.Moments.Variance
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Definitions.hex_5b.hex_55.Def_SLT_EfronStein
import Theorems.hex_ac.hex_0f.Thm_map_update_prod_pi

set_option autoImplicit false
open MeasureTheory ProbabilityTheory
variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
variable {μs : Fin n → Measure Ω} [∀ i, IsProbabilityMeasure (μs i)]
local notation "μˢ" => Measure.pi μs
variable (i : Fin n) (f : (Fin n → Ω) → ℝ)
theorem _root_.solution (hf : Integrable f μˢ) :
    ∫ y, ∫ x, f (Function.update x i y) ∂μˢ ∂(μs i) = ∫ z, f z ∂μˢ := by
  set g : Ω × (Fin n → Ω) → ℝ := fun p => f (Function.update p.2 i p.1) with hg_def
  have h1 : ∫ y, ∫ x, f (Function.update x i y) ∂μˢ ∂(μs i) = ∫ p, g p ∂((μs i).prod μˢ) := by
    rw [integral_prod]
    have hmp : MeasurePreserving (fun p : Ω × (Fin n → Ω) => Function.update p.2 i p.1)
               ((μs i).prod μˢ) μˢ := by
      constructor
      · have : (fun p : Ω × (Fin n → Ω) => Function.update p.2 i p.1) =
               (fun q : (Fin n → Ω) × Ω => Function.update q.1 i q.2) ∘ Prod.swap := rfl
        rw [this]
        exact (measurable_update' (a := i)).comp measurable_swap
      · exact map_update_prod_pi i
    exact hmp.integrable_comp hf.aestronglyMeasurable |>.mpr hf
  rw [h1, hg_def, ← integral_map]
  · rw [map_update_prod_pi]
  · have : (fun p : Ω × (Fin n → Ω) => Function.update p.2 i p.1) =
           (fun q : (Fin n → Ω) × Ω => Function.update q.1 i q.2) ∘ Prod.swap := rfl
    rw [this]
    exact ((measurable_update' (a := i)).comp measurable_swap).aemeasurable
  · rw [map_update_prod_pi]; exact hf.aestronglyMeasurable
