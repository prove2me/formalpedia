-- Prove2me | solution 1 for EfronSteinApp.compactlySupported_smooth_integrable_sq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:13:58.185148+00:00
-- url     : https://prove2.me/submissions/87d76f58-0709-4849-a486-95bef1873bb0

import Definitions.hex_13.hex_cd.Def_SLT_GaussianPoincare_RademacherApprox
import Definitions.hex_5b.hex_55.Def_SLT_EfronStein
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Topology.Algebra.Support
import Mathlib.Analysis.Normed.Group.Bounded
import Definitions.hex_99.hex_42.Def_SLT_GaussianPoincare_EfronSteinApp
import Theorems.hex_9d.hex_4f.Thm_EfronSteinApp_CompactlySupportedSmooth_continuous
import Theorems.hex_b0.hex_89.Thm_EfronSteinApp_CompactlySupportedSmooth_bounded
import Theorems.hex_9c.hex_0c.Thm_EfronSteinApp_integrable_sq_of_bounded

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Filter
open scoped ENNReal Topology
open EfronSteinApp
variable {Ω : Type*}
variable [MeasurableSpace Ω]
namespace EfronSteinApp
theorem _root_.solution {f : ℝ → ℝ}
    (hf : CompactlySupportedSmooth f)
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : AEStronglyMeasurable X P) :
    Integrable (fun ω => (f (X ω))^2) P := by
  obtain ⟨C, hC⟩ := hf.bounded
  apply integrable_sq_of_bounded (C := max 0 C)
  · exact hf.continuous.aestronglyMeasurable.comp_aemeasurable hX.aemeasurable
  · exact le_max_left 0 C
  · exact ae_of_all P (fun ω => (hC (X ω)).trans (le_max_right 0 C))
end EfronSteinApp
