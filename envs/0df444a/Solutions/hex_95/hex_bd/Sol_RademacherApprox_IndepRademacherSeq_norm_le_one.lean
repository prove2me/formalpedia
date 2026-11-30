-- Prove2me | solution 1 for RademacherApprox.IndepRademacherSeq.norm_le_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:12:56.460731+00:00
-- url     : https://prove2.me/submissions/6590ffd0-dfda-4c9a-b545-cc29b799f8d1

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
variable {Ω : Type*} [MeasurableSpace Ω]
variable (Ω : Type*) [MeasurableSpace Ω]
variable {Ω}
variable {P : ProbabilityMeasure Ω}
namespace RademacherApprox
namespace IndepRademacherSeq
theorem _root_.solution (seq : IndepRademacherSeq Ω P) (i : ℕ) :
    ∀ᵐ ω ∂(↑P : Measure Ω), ‖seq.ε i ω‖ ≤ 1 := by
  -- The law of ε_i is the Rademacher measure, which is supported on {-1, 1}
  have h := seq.isRademacher i
  -- Show that ‖x‖ ≤ 1 for all x in the support of rademacherMeasure
  have hae : ∀ᵐ x ∂rademacherMeasure, ‖x‖ ≤ 1 := by
    simp only [rademacherMeasure]
    rw [ae_add_measure_iff]
    have hmeas : MeasurableSet {x : ℝ | ‖x‖ ≤ 1} := by measurability
    constructor <;> {
      have hhalf : (1 / 2 : ℝ≥0∞) ≠ 0 := by
        exact ne_of_gt <| ENNReal.half_pos (by simp)
      rw [Measure.ae_ennreal_smul_measure_iff hhalf]
      rw [ae_dirac_iff hmeas]
      simp
    }
  rw [← h] at hae
  exact ae_of_ae_map (seq.measurable i).aemeasurable hae
end IndepRademacherSeq
end RademacherApprox
