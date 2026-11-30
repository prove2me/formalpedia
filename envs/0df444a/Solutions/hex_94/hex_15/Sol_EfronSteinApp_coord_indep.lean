-- Prove2me | solution 1 for EfronSteinApp.coord_indep
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:12:53.327535+00:00
-- url     : https://prove2.me/submissions/e3dde8b7-ab0f-4543-92f6-4e5295d25cb2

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
open RademacherApprox
variable (n : ℕ)
namespace EfronSteinApp
theorem _root_.solution : iIndepFun (fun i : Fin n => (fun x : RademacherSpace n => x i))
    (rademacherProductMeasure n) := by
  unfold rademacherProductMeasure
  -- Apply iIndepFun_pi with identity functions
  have h := ProbabilityTheory.iIndepFun_pi (𝓧 := fun _ => ℝ) (Ω := fun _ => ℝ)
    (μ := fun _ : Fin n => rademacherMeasure) (X := fun _ => id)
    (fun _ => aemeasurable_id)
  simp only [id_eq] at h
  exact h
end EfronSteinApp
