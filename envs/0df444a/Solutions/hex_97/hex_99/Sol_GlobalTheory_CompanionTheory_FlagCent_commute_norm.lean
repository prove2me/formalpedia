-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FlagCent.commute_norm
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T08:57:19.61829+00:00
-- url     : https://prove2.me/submissions/74b89dae-53af-4818-8596-f73b2cc6b029

import Definitions.hex_fc.hex_76.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwCentPreservesFlag
import Definitions.hex_0f.hex_5a.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_QuotVanish
import Mathlib
import Mathlib.Tactic
set_option maxHeartbeats 1000000

section
open Matrix PositivityTheory.Rg.BcB PositivityTheory.Rg.Tf.Loc
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FlagCent
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix PositivityTheory.Rg.BcB PositivityTheory.Rg.Tf.Loc
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FlagCent
variable {K : Type} [Field K] {n : ℕ}
theorem _root_.solution (σ : K →+* K) (hσ : ∀ x, σ (σ x) = x) {d t : GL (Fin n) K}
    (ht : t ∈ twCent (thetaR σ n) d) :
    t * (d * thetaR σ n d) = (d * thetaR σ n d) * t  := by
  have h1 : t⁻¹ * d * thetaR σ n t = d := ht
  have h2 : d * thetaR σ n t = t * d := by
    have := congrArg (fun z => t * z) h1
    simpa only [mul_assoc, mul_inv_cancel_left] using this
  have inv : thetaR σ n (thetaR σ n t) = t := by
    apply Units.ext
    have v : ∀ g : GL (Fin n) K, ((thetaR σ n g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)
        = ((((g⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)).map σ)ᵀ := fun g => rfl
    have w : (((thetaR σ n t)⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)
        = (((t : GL (Fin n) K) : Matrix (Fin n) (Fin n) K).map σ)ᵀ := rfl
    rw [v, w]
    ext i j
    simp only [Matrix.transpose_apply, Matrix.map_apply, hσ]
  have h3 : thetaR σ n d * t = thetaR σ n t * thetaR σ n d := by
    have := congrArg (thetaR σ n) h2
    rwa [map_mul, map_mul, inv] at this
  rw [← mul_assoc, ← h2, mul_assoc, ← h3, ← mul_assoc]

