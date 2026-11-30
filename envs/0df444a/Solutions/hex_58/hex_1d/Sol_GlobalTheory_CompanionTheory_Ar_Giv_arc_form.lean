-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Giv.arc_form
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T09:49:18.844733+00:00
-- url     : https://prove2.me/submissions/d92582e0-39e5-4d0b-bc48-719bd4c79f64

import Mathlib
import Definitions.hex_dd.hex_a1.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedExcChart
import Definitions.hex_53.hex_af.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DualStackedGraphBihomogeneous
import Definitions.hex_a2.hex_9c.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DualStackedExceptionalBase

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Giv
open GroundTheory.Heights₂.Heights ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I4 MvPolynomial NumberField Matrix
noncomputable section
variable {K : Type} [Field K] {i m : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.Giv
theorem _root_.solution (p : K) (y₀ : Fin i → K) (g : Fin m → Fin i → K) (φ : Fin i → K) :
    eval₂Hom (C : K →+* MvPolynomial (Fin (m + 1)) K)
        (fun j => C p * (C (y₀ j) * X 0 + ∑ l, C (g l j) * X l.succ)) (∑ j, C (φ j) * X j) =
      C p * (C (φ ⬝ᵥ y₀) * X 0 + ∑ l, C (φ ⬝ᵥ g l) * X l.succ) := by
  have hj : ∀ j, eval₂Hom (C : K →+* MvPolynomial (Fin (m + 1)) K)
      (fun j => C p * (C (y₀ j) * X 0 + ∑ l, C (g l j) * X l.succ)) (C (φ j) * X j) =
      C p * (C (φ j * y₀ j) * X 0 + ∑ l, C (φ j * g l j) * X l.succ) := by
    intro j
    rw [map_mul, eval₂Hom_C, eval₂Hom_X']
    simp only [C_mul, mul_assoc, ← Finset.mul_sum]
    ring
  rw [map_sum, Finset.sum_congr rfl fun j _ => hj j, ← Finset.mul_sum, Finset.sum_add_distrib,
    ← Finset.sum_mul, Finset.sum_comm]
  simp only [dotProduct, map_sum, Finset.sum_mul]
end GlobalTheory.CompanionTheory.Ar.Giv
