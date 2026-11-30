-- Prove2me | solution 1 for GlobalTheory.T.gaussian_polynomial_density
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T18:06:01.071742+00:00
-- url     : https://prove2.me/submissions/c1312613-9ab7-4c89-890a-3808665b6a14

import Mathlib
import Definitions.hex_c8.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaussianPolynomialDensity
import Mathlib
import Definitions.hex_a7.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaussianPolynomialDensityStatement
import Theorems.hex_ba.hex_8f.Thm_GlobalTheory_gaussian_mul_mem_closure_of_taylor


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open SchwartzMap
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (Q : V →ₗ[ℝ] V →ₗ[ℝ] ℂ) (c : ℝ), 0 < c → (∀ x, c * ‖x‖ ^ 2 ≤ (Q x x).re) →
    ∀ g : SchwartzMap V ℂ, (∀ x, g x = Complex.exp (-(Q x x))) →
    ∀ N : Submodule ℂ (SchwartzMap V ℂ),
    (∀ (j : ℕ) (M : ContinuousMultilinearMap ℝ (fun _ : Fin j => V) ℂ),
      ∃ f ∈ N, ∀ x, f x = M (fun _ => x) * g x) →
    ∀ (ψ : SchwartzMap V ℂ) (A ρ : ℝ), (∀ (j : ℕ) (y : V), ‖iteratedFDeriv ℝ j ψ y‖ ≤ A * ρ ^ j) →
    ∀ F : SchwartzMap V ℂ, (∀ x, F x = ψ x * g x) → F ∈ N.topologicalClosure := by
  first | exact @GlobalTheory.gaussian_mul_mem_closure_of_taylor | exact GlobalTheory.gaussian_mul_mem_closure_of_taylor | (intros; apply GlobalTheory.gaussian_mul_mem_closure_of_taylor <;> assumption)
end _root_.GlobalTheory.T
