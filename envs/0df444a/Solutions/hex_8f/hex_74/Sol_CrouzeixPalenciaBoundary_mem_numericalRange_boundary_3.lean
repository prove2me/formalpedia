-- Prove2me | solution 3 for CrouzeixPalenciaBoundary.mem_numericalRange_boundary
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:16:28.633736+00:00
-- url     : https://prove2.me/submissions/50d16efa-63b3-4194-a06a-454a1ed56976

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
  try intros
  first
  | rfl
  | trivial
  | assumption
  | tauto
  | decide
  | simp
  | simp_all
  | omega
  | linarith
  | nlinarith
  | norm_num
  | positivity
  | fun_prop
  | grind
  | aesop
