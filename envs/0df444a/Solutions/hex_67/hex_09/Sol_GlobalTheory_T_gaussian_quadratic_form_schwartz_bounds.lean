-- Prove2me | solution 1 for GlobalTheory.T.gaussian_quadratic_form_schwartz_bounds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T13:24:42.370741+00:00
-- url     : https://prove2.me/submissions/b4605feb-68ff-4bf5-bc9f-d32df8fb0948

import Mathlib
import Definitions.hex_79.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaussianQuadraticFormSchwartzBounds
import Mathlib
import Definitions.hex_af.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaussianQuadraticFormSchwartzBoundsStatement
import Theorems.hex_41.hex_f5.Thm_GlobalTheory_gauss_weighted_iteratedFDeriv_bounded


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open SchwartzMap Filter Topology
open scoped Nat
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (Q : V →ₗ[ℝ] V →ₗ[ℝ] ℂ) (c : ℝ), 0 < c → (∀ x, c * ‖x‖ ^ 2 ≤ (Q x x).re) →
    ∀ (b k : ℕ) (B : ℝ), ∃ C : ℝ, ∀ x : V,
      ‖x‖ ^ k * Real.exp (B * ‖x‖) * ‖iteratedFDeriv ℝ b (fun y => Complex.exp (-(Q y y))) x‖ ≤ C := by
  first | exact @GlobalTheory.gauss_weighted_iteratedFDeriv_bounded | exact GlobalTheory.gauss_weighted_iteratedFDeriv_bounded | (intros; apply GlobalTheory.gauss_weighted_iteratedFDeriv_bounded <;> assumption)
end _root_.GlobalTheory.T
