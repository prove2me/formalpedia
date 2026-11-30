-- Prove2me | solution 1 for EfronSteinApp.sq_diff_condExp_eq_quarter_sq_diff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:13:24.338994+00:00
-- url     : https://prove2.me/submissions/61e9488a-3da4-4bbc-88a3-eb479690f890

import Definitions.hex_13.hex_cd.Def_SLT_GaussianPoincare_RademacherApprox
import Definitions.hex_5b.hex_55.Def_SLT_EfronStein
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Topology.Algebra.Support
import Mathlib.Analysis.Normed.Group.Bounded
import Definitions.hex_99.hex_42.Def_SLT_GaussianPoincare_EfronSteinApp
import Theorems.hex_68.hex_e8.Thm_EfronSteinApp_Z_minus_condExp_eps_pos
import Theorems.hex_df.hex_3d.Thm_EfronSteinApp_Z_minus_condExp_eps_neg

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Filter
open scoped ENNReal Topology
open EfronSteinApp
open RademacherApprox
variable {Ω : Type*} {n : ℕ}
namespace EfronSteinApp
theorem _root_.solution (f : ℝ → ℝ) (ε : ℕ → Ω → ℝ) (i : Fin n)
    (ω : Ω) (hε : ε i ω = 1 ∨ ε i ω = -1) :
    (f (rademacherSum ε n ω) - (ZPlus f ε i ω + ZMinus f ε i ω) / 2)^2 =
    (1/4) * (ZPlus f ε i ω - ZMinus f ε i ω)^2 := by
  rcases hε with h | h
  · -- εᵢ = +1: Z = Z⁺
    rw [Z_minus_condExp_eps_pos f ε i ω h]
    ring
  · -- εᵢ = -1: Z = Z⁻
    rw [Z_minus_condExp_eps_neg f ε i ω h]
    ring
end EfronSteinApp
