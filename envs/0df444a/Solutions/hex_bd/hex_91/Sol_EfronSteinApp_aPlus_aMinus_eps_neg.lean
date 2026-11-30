-- Prove2me | solution 1 for EfronSteinApp.aPlus_aMinus_eps_neg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:13:22.533866+00:00
-- url     : https://prove2.me/submissions/d1a662d5-802b-4758-bfb3-55182de1155f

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
variable {Ω : Type*} {n : ℕ}
namespace EfronSteinApp
theorem _root_.solution (ε : ℕ → Ω → ℝ) (i : Fin n) (ω : Ω) (h : ε i ω = -1) :
    aPlus ε i ω = rademacherSum ε n ω + 2 / Real.sqrt n ∧
    aMinus ε i ω = rademacherSum ε n ω := by
  unfold aPlus aMinus
  simp only [h, sub_neg_eq_add, add_neg_cancel, zero_div, sub_zero]
  constructor
  · norm_num
  · trivial
end EfronSteinApp
