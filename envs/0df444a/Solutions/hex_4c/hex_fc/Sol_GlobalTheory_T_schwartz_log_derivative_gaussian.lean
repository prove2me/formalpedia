-- Prove2me | solution 1 for GlobalTheory.T.schwartz_log_derivative_gaussian
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T02:20:50.065897+00:00
-- url     : https://prove2.me/submissions/62f70a06-133d-4458-a29b-14b5e9d767aa

import Mathlib
import Definitions.hex_86.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzLogDerivativeGaussian
import Mathlib
import Definitions.hex_bd.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzLogDerivativeGaussianStatement
import Theorems.hex_5d.hex_24.Thm_GlobalTheory_schwartz_gaussian_of_fderiv_eq_linear_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] (f : SchwartzMap V ℂ), f ≠ 0 →
    ∀ (P : V → V →ₗ[ℝ] ℂ), (∀ x α, fderiv ℝ (⇑f) x α = P α x * f x) →
    ∃ (Q : V →ₗ[ℝ] V →ₗ[ℝ] ℂ) (z : ℂ), (∀ x, x ≠ 0 → 0 < (Q x x).re) ∧ ∀ x, f x = z * Complex.exp (-(Q x x)) := by
  first | exact @GlobalTheory.schwartz_gaussian_of_fderiv_eq_linear_mul | exact GlobalTheory.schwartz_gaussian_of_fderiv_eq_linear_mul | (intros; apply GlobalTheory.schwartz_gaussian_of_fderiv_eq_linear_mul <;> assumption)
end _root_.GlobalTheory.T
