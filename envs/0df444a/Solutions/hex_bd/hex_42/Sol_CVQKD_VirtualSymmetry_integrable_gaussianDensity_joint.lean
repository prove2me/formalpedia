-- Prove2me | solution 1 for CVQKD.VirtualSymmetry.integrable_gaussianDensity_joint
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:19:07.973002+00:00
-- url     : https://prove2.me/submissions/dee6084d-49b0-40c8-806c-ff285161ad34

import Definitions.hex_de.hex_ac.Def_CVQKD_VirtualSymmetry_GaussianLaw
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry

noncomputable section

/-! The normalized isotropic classical Gaussian law, in ordinary 2n-dimensional
real/imaginary Lebesgue volume. The scale may approach zero without a uniform bound. -/
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open CVQKD
open CVQKD.VirtualSymmetry
variable {L : Type*} [MeasurableSpace L] {μ : Measure L} [IsProbabilityMeasure μ]

theorem solution (n : ℕ) {s : L → ℝ}
    (hsm : Measurable s) (hs : ∀ᵐ l ∂μ, 0 < s l) :
    Integrable (fun p : L × Outcome n => gaussianDensity n (s p.1) p.2) (μ.prod volume) := by
  apply (integrable_prod_iff (measurable_gaussianDensity_comp n hsm).aestronglyMeasurable).mpr
  constructor
  · filter_upwards [hs] with l hl
    exact integrable_gaussianDensity n hl
  · have he : (fun l => ∫ y : Outcome n, ‖gaussianDensity n (s l) y‖ ∂volume) =ᵐ[μ]
        (fun _ => (1 : ℝ)) := by
      filter_upwards [hs] with l hl
      simp only [Real.norm_of_nonneg (gaussianDensity_nonneg n hl _)]
      exact integral_gaussianDensity n hl
    exact (integrable_congr he).mpr (integrable_const 1)
