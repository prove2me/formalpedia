-- Prove2me | solution 1 for EfronSteinApp.coord_isRademacher
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:13:46.098103+00:00
-- url     : https://prove2.me/submissions/76bdb05e-dcd6-4fec-8d31-3622195f997c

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
theorem _root_.solution (i : Fin n) :
    IsRademacher (rademacherProductMeasure n) (fun x : RademacherSpace n => x i) := by
  unfold IsRademacher rademacherProductMeasure
  -- Use that Measure.map (eval i) (Measure.pi μ) = (∏ j ≠ i, μ j univ) • μ i
  -- For probability measures, this simplifies to μ i
  have h := MeasureTheory.Measure.pi_map_eval (fun _ : Fin n => rademacherMeasure) i
  simp only [Finset.prod_eq_one (fun j _ => measure_univ), one_smul] at h
  exact h
end EfronSteinApp
