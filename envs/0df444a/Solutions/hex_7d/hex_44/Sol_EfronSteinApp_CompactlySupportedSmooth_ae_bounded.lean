-- Prove2me | solution 1 for EfronSteinApp.CompactlySupportedSmooth.ae_bounded
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:12:42.030184+00:00
-- url     : https://prove2.me/submissions/5fa76f2e-b309-451c-b53c-139d8a42185e

import Definitions.hex_13.hex_cd.Def_SLT_GaussianPoincare_RademacherApprox
import Definitions.hex_5b.hex_55.Def_SLT_EfronStein
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Topology.Algebra.Support
import Mathlib.Analysis.Normed.Group.Bounded
import Definitions.hex_99.hex_42.Def_SLT_GaussianPoincare_EfronSteinApp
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
namespace CompactlySupportedSmooth
theorem _root_.solution {f : ℝ → ℝ} (hf : CompactlySupportedSmooth f)
    {P : Measure Ω} {X : Ω → ℝ} :
    ∃ C : ℝ, ∀ᵐ ω ∂P, ‖f (X ω)‖ ≤ C := by
  obtain ⟨C, hC⟩ := hf.bounded
  exact ⟨C, ae_of_all P (bounded_comp_bounded hC)⟩
end CompactlySupportedSmooth
end EfronSteinApp
