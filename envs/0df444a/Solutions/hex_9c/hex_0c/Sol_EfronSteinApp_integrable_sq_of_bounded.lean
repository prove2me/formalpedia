-- Prove2me | solution 1 for EfronSteinApp.integrable_sq_of_bounded
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:00:13.590073+00:00
-- url     : https://prove2.me/submissions/cc6eaefc-917e-45be-8c99-fdd81bf06742

import Definitions.hex_13.hex_cd.Def_SLT_GaussianPoincare_RademacherApprox
import Definitions.hex_5b.hex_55.Def_SLT_EfronStein
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Topology.Algebra.Support
import Mathlib.Analysis.Normed.Group.Bounded
import Definitions.hex_99.hex_42.Def_SLT_GaussianPoincare_EfronSteinApp

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Filter
open scoped ENNReal Topology
open EfronSteinApp
variable {Ω : Type*}
variable [MeasurableSpace Ω]
namespace EfronSteinApp
theorem _root_.solution {P : Measure Ω} [IsFiniteMeasure P]
    {g : Ω → ℝ} (hg : AEStronglyMeasurable g P) {C : ℝ} (hC : 0 ≤ C)
    (hbdd : ∀ᵐ ω ∂P, ‖g ω‖ ≤ C) :
    Integrable (fun ω => (g ω)^2) P := by
  apply Integrable.of_bound (hg.pow 2) (C^2)
  filter_upwards [hbdd] with ω hω
  simp only [Pi.pow_apply, Real.norm_eq_abs]
  rw [abs_pow]
  calc |g ω|^2 ≤ ‖g ω‖^2 := by rw [Real.norm_eq_abs]
    _ ≤ C^2 := by
        apply sq_le_sq'
        · calc -C ≤ 0 := neg_nonpos.mpr hC
            _ ≤ ‖g ω‖ := norm_nonneg _
        · exact hω
end EfronSteinApp
