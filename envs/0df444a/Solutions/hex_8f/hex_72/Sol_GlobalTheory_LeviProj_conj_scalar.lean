-- Prove2me | solution 1 for GlobalTheory.LeviProj.conj_scalar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T23:54:15.534344+00:00
-- url     : https://prove2.me/submissions/b69a9e37-652f-4b2c-b83b-411c239c6b0b

import Mathlib
import Definitions.hex_2e.hex_f4.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsStandardIndModule
import Definitions.hex_7d.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParabolicProjectionToLevi
import Theorems.hex_40.hex_a5.Thm_GlobalTheory_RealIwasawa_uMat_mul_inv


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
theorem _root_.solution {p g : UJ ε} {U' : Submodule ℂ (Fin n → ℂ)} {c : ℂ} {y : Fin n → ℂ}
    (hp : ∀ y ∈ U', uMat p *ᵥ y ∈ U') (h : uMat g *ᵥ (uMat p⁻¹ *ᵥ y) - c • (uMat p⁻¹ *ᵥ y) ∈ U') :
    uMat (p * g * p⁻¹) *ᵥ y - c • y ∈ U' := by
  have := hp _ h
  rwa [mulVec_sub, mulVec_smul, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec, GlobalTheory.RealIwasawa.uMat_mul_inv,
    one_mulVec] at this
end GlobalTheory.LeviProj
