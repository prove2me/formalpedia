-- Prove2me | solution 1 for GlobalTheory.T.eq_exp_fockGaussianForm_of_heisenbergDerivative_eq
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T07:29:51.028652+00:00
-- url     : https://prove2.me/submissions/2b4cada3-4c0f-4196-8a0f-15d3e2dbc7e0

import Mathlib
import Definitions.hex_fb.hex_29.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EqExpFockGaussianFormOfHeisenbergDerivativeEq
import Mathlib
import Definitions.hex_0f.hex_84.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PairInfApply
import Definitions.hex_a5.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockFormApply
import Definitions.hex_5d.hex_57.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EqExpFockGaussianFormOfHeisenbergDerivativeEqStatement
import Theorems.hex_e5.hex_ad.Thm_GlobalTheory_FockFamily_solution_eq_gauss
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
set_option maxHeartbeats 1000000
theorem solution : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] (β : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (J : (V × V) →ₗ[ℝ] (V × V)), IsUnit (GlobalTheory.FockFamily.blockB J) → ∀ g : V → ℂ, Differentiable ℝ g →
    (∀ w x, GlobalTheory.GaussLine.dHeis β (J w) g x = Complex.I * GlobalTheory.GaussLine.dHeis β w g x) →
    ∀ x, g x = g 0 * Complex.exp (GlobalTheory.FockFamily.fockForm β J x x) := by
  first | exact @GlobalTheory.FockFamily.solution_eq_gauss | exact GlobalTheory.FockFamily.solution_eq_gauss | (intros; apply GlobalTheory.FockFamily.solution_eq_gauss <;> assumption)
