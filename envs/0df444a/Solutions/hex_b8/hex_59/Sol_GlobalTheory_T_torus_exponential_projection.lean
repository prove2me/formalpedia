-- Prove2me | solution 1 for GlobalTheory.T.torus_exponential_projection
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:35:32.212158+00:00
-- url     : https://prove2.me/submissions/fa85f0b9-424f-4e64-946c-d0b5c87ff139

import Mathlib
import Definitions.hex_24.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusExponentialProjection
import Mathlib
import Definitions.hex_96.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemNilRad
import Definitions.hex_15.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusExponentialProjectionStatement
import Theorems.hex_1f.hex_a3.Thm_GlobalTheory_TorFin_TorusExp_exp_torus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.TorFin
open scoped ContDiff
set_option maxHeartbeats 1000000
theorem solution : ∀ (n : ℕ) (J : Matrix (Fin n) (Fin n) ℂ), Jᴴ = J → ∀ x y : Fin n → ℂ, (star x ᵥ* J) ⬝ᵥ x = 0 → (star y ᵥ* J) ⬝ᵥ y = 0 → (star x ᵥ* J) ⬝ᵥ y = 1 → ∀ ζ : ℂ, IsSkew J (ζ • projL J x y - star ζ • projL J y x) ∧ NormedSpace.exp (ζ • projL J x y - star ζ • projL J y x) = torMat J x y (Complex.exp ζ) := by
  first | exact @GlobalTheory.TorFin.TorusExp.exp_torus | exact GlobalTheory.TorFin.TorusExp.exp_torus | (intros; apply GlobalTheory.TorFin.TorusExp.exp_torus <;> assumption)
