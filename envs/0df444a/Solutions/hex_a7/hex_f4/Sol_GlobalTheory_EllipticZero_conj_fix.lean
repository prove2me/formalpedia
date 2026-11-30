-- Prove2me | solution 1 for GlobalTheory.EllipticZero.conj_fix
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T12:19:37.288214+00:00
-- url     : https://prove2.me/submissions/f20b4425-3a45-4f9b-92c8-3d6a6b4f5ffd

import Mathlib
import Definitions.hex_a4.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteIndexOfGammaLe
import Definitions.hex_e5.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_JInvariantEqualSl2OrbitStatement
import Definitions.hex_61.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EllipticPointsStabilizer
import Theorems.hex_5b.hex_ed.Thm_GlobalTheory_EllipticZero_denom_mul_SL

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperHalfPlane Filter GlobalTheory.OddFrame
open ModularForm (E₄ E₆)
open scoped MatrixGroups ModularForm Manifold Topology
open GlobalTheory GlobalTheory.EllipticZero
namespace GlobalTheory.EllipticZero
theorem _root_.solution (γ u : SL(2, ℤ)) (σ : ℍ) (hu : u • σ = σ) :
    (γ * u * γ⁻¹) • (γ • σ) = γ • σ ∧
      denom ((γ * u * γ⁻¹ : SL(2, ℤ)) : GL (Fin 2) ℝ) ((γ • σ : ℍ) : ℂ)
        = denom (u : GL (Fin 2) ℝ) σ := by
  refine ⟨by rw [mul_smul, mul_smul, inv_smul_smul, hu], ?_⟩
  have h1 := denom_mul_SL (γ * u * γ⁻¹) γ σ
  have h2 := denom_mul_SL γ u σ
  rw [inv_mul_cancel_right, h2, hu, mul_comm] at h1
  exact (mul_right_cancel₀ (denom_ne_zero _ _) h1).symm
end GlobalTheory.EllipticZero
