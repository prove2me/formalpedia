-- Prove2me | solution 1 for EfronSteinApp.compactlySupported_smooth_integrable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:12:42.81301+00:00
-- url     : https://prove2.me/submissions/b1389126-e6a3-45b1-baf4-2e5c6073ac79

import Definitions.hex_13.hex_cd.Def_SLT_GaussianPoincare_RademacherApprox
import Definitions.hex_5b.hex_55.Def_SLT_EfronStein
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Topology.Algebra.Support
import Mathlib.Analysis.Normed.Group.Bounded
import Definitions.hex_99.hex_42.Def_SLT_GaussianPoincare_EfronSteinApp
import Theorems.hex_9d.hex_4f.Thm_EfronSteinApp_CompactlySupportedSmooth_continuous
import Theorems.hex_b0.hex_89.Thm_EfronSteinApp_CompactlySupportedSmooth_bounded
import Theorems.hex_de.hex_17.Thm_EfronSteinApp_bounded_comp_bounded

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
    Integrable (fun ω => f (X ω)) P := by
  obtain ⟨C, hC⟩ := hf.bounded
  apply Integrable.of_bound
    (hf.continuous.aestronglyMeasurable.comp_aemeasurable hX.aemeasurable)
    C (ae_of_all P (bounded_comp_bounded hC))
end EfronSteinApp
