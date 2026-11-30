-- Prove2me | solution 1 for RademacherApprox.rademacher_second_moment
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:58:51.4278+00:00
-- url     : https://prove2.me/submissions/1e9dfd13-fd01-41ac-838a-7d775cd51563

import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.IdentDistrib
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Notation
import Mathlib.Probability.Moments.Variance
import Definitions.hex_13.hex_cd.Def_SLT_GaussianPoincare_RademacherApprox

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Filter
open scoped ENNReal Topology
open RademacherApprox
namespace RademacherApprox
theorem _root_.solution : ∫ x, x^2 ∂rademacherMeasure = 1 := by
  simp only [rademacherMeasure]
  rw [integral_add_measure, integral_smul_measure, integral_smul_measure]
  · rw [integral_dirac' (fun x => x^2) (-1) (stronglyMeasurable_id.pow _),
        integral_dirac' (fun x => x^2) (1) (stronglyMeasurable_id.pow _)]
    norm_num
  · apply Integrable.smul_measure _ (by simp)
    apply integrable_dirac
    simp
  · apply Integrable.smul_measure _ (by simp)
    apply integrable_dirac
    simp
end RademacherApprox
