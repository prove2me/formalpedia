-- Prove2me | solution 2 for CrouzeixPalenciaBoundary.mem_numericalRange_boundary
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:40:11.029612+00:00
-- url     : https://prove2.me/submissions/63de0a75-7017-4f35-b678-310ff426af71

import Definitions.hex_70.hex_d0.Def_Operator
import Definitions.hex_63.hex_27.Def_Operator_BoundaryCheck
set_option autoImplicit false
open Complex ContinuousLinearMap Metric Polynomial Set
open scoped ENNReal InnerProductSpace Interval Real
open CrouzeixPalenciaBoundary
universe u
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
theorem solution (A : E →L[ℂ] E) (z : ℂ) :
    z ∈ numericalRange A ↔ ∃ x : E, ‖x‖ = 1 ∧ ⟪x, A x⟫_ℂ = z := by 
  exact Iff.rfl
