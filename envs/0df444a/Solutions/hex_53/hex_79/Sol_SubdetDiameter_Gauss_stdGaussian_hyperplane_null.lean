-- Prove2me | solution 1 for SubdetDiameter.Gauss.stdGaussian_hyperplane_null
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T11:38:40.112778+00:00
-- url     : https://prove2.me/submissions/85e4ad62-4e2d-404e-8626-8dc160254eff

import Mathlib
import Definitions.hex_58.hex_c5.Def_Hirsch_model
import Definitions.hex_89.hex_1a.Def_SubdetDiameter_Polytope_model
import Theorems.hex_ef.hex_c8.Thm_SubdetDiameter_Gauss_stdGaussian_density
open scoped RealInnerProductSpace
open MeasureTheory ProbabilityTheory
theorem solution (n : ℕ) (h : EuclideanSpace ℝ (Fin n)) (hh : h ≠ 0) :
    stdGaussian (EuclideanSpace ℝ (Fin n)) {x | ⟪x, h⟫ = 0} = 0 := by
  rw [SubdetDiameter.Gauss.stdGaussian_density n]
  apply withDensity_absolutelyContinuous
  let s : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := LinearMap.ker (innerₛₗ ℝ h)
  have hs : s ≠ ⊤ := by
    intro htop
    have : h ∈ s := htop ▸ Submodule.mem_top
    simp only [s, LinearMap.mem_ker, innerₛₗ_apply_apply] at this
    exact hh (inner_self_eq_zero.mp this)
  have heq : {x : EuclideanSpace ℝ (Fin n) | ⟪x, h⟫ = 0} = (s : Set _) := by
    ext x
    simp [s, real_inner_comm]
  rw [heq]
  exact Measure.addHaar_submodule volume s hs
