-- Prove2me | solution 1 for Mata2024.Bridges.separableScaleBandIntegral
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T19:49:50.864191+00:00
-- url     : https://prove2.me/submissions/35461f66-cb55-4628-b622-5cfd0b137450

import Mathlib
open MeasureTheory Set Filter
open scoped ENNReal NNReal
noncomputable section
set_option autoImplicit false

theorem solution (b C k : ℝ) (hb : 0<b) (hC : 0≤C)
    (u v f : ℝ→ℝ) (hu : IntegrableOn u (Ioo 0 b)) (hv : IntegrableOn v (Ioo 0 b))
    (hf : Measurable f) (hB : ∀ t∈Ioo 0 b,‖f t‖≤C) :
    (∫ y in Ioo (0:ℝ) b,(k*u y-v y)*f y) =
      k*(∫ y in Ioo (0:ℝ) b,u y*f y)-∫ y in Ioo (0:ℝ) b,v y*f y := by
  have hfb : ∀ᵐ t ∂(volume.restrict (Ioo (0:ℝ) b)), ‖f t‖ ≤ C := by
    rw [ae_restrict_iff' measurableSet_Ioo]
    exact Filter.Eventually.of_forall hB
  have h1 : IntegrableOn (fun y => u y * f y) (Ioo 0 b) :=
    Integrable.mul_bdd hu hf.aestronglyMeasurable hfb
  have h2 : IntegrableOn (fun y => v y * f y) (Ioo 0 b) :=
    Integrable.mul_bdd hv hf.aestronglyMeasurable hfb
  have e : (fun y => (k*u y-v y)*f y) = fun y => k*(u y*f y) - v y * f y := by
    funext y; ring
  rw [e, integral_sub (h1.const_mul k) h2, integral_const_mul]
