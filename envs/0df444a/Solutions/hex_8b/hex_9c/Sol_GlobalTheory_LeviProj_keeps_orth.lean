-- Prove2me | solution 1 for GlobalTheory.LeviProj.keeps_orth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T23:48:06.803542+00:00
-- url     : https://prove2.me/submissions/7529dc36-3b6c-453d-b077-452ff8a77edb

import Mathlib
import Definitions.hex_2e.hex_f4.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsStandardIndModule
import Definitions.hex_7d.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParabolicProjectionToLevi
import Theorems.hex_ed.hex_c3.Thm_GlobalTheory_RealInd_conjTranspose_inv_mul_Jm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagLeviGroup GlobalTheory.GKModule GlobalTheory.RealInd
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.LeviProj
variable {n a : ℕ} {ε : Fin n → Bool} {j : Fin a → ℕ} {W : Flag n a}
namespace GlobalTheory.LeviProj
theorem _root_.solution {p : UJ ε} {U : Submodule ℂ (Fin n → ℂ)} (hp : ∀ y ∈ U, uMat p *ᵥ y ∈ U) {y : Fin n → ℂ}
    (hy : ∀ z ∈ U, star z ⬝ᵥ (Jm ε *ᵥ y) = 0) : ∀ z ∈ U, star z ⬝ᵥ (Jm ε *ᵥ (uMat p⁻¹ *ᵥ y)) = 0 := fun z hz => by
  have e := conjTranspose_inv_mul_Jm p⁻¹
  rw [inv_inv] at e
  rw [mulVec_mulVec, ← e, ← mulVec_mulVec, dotProduct_mulVec, ← star_mulVec]
  exact hy _ (hp z hz)
end GlobalTheory.LeviProj
