-- Prove2me | solution 1 for EfronSteinApp.CompactlySupportedSmooth.bounded
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:13:31.347674+00:00
-- url     : https://prove2.me/submissions/220391cc-5219-4720-8a09-a1db82619377

import Definitions.hex_13.hex_cd.Def_SLT_GaussianPoincare_RademacherApprox
import Definitions.hex_5b.hex_55.Def_SLT_EfronStein
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Topology.Algebra.Support
import Mathlib.Analysis.Normed.Group.Bounded
import Definitions.hex_99.hex_42.Def_SLT_GaussianPoincare_EfronSteinApp
import Theorems.hex_9d.hex_4f.Thm_EfronSteinApp_CompactlySupportedSmooth_continuous
import Theorems.hex_b4.hex_83.Thm_EfronSteinApp_compactlySupported_continuous_bounded

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Filter
open scoped ENNReal Topology
open EfronSteinApp
variable {Ω : Type*}
namespace EfronSteinApp
namespace CompactlySupportedSmooth
theorem _root_.solution {f : ℝ → ℝ} (hf : CompactlySupportedSmooth f) :
    ∃ C : ℝ, ∀ x : ℝ, ‖f x‖ ≤ C :=
  compactlySupported_continuous_bounded hf.continuous hf.2
end CompactlySupportedSmooth
end EfronSteinApp
