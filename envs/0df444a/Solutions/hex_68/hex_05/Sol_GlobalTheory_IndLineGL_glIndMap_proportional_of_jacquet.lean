-- Prove2me | solution 1 for GlobalTheory.IndLineGL.glIndMap_proportional_of_jacquet
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:14:50.083756+00:00
-- url     : https://prove2.me/submissions/46456d58-80b9-4672-a985-d34a46ea7ed9

import Mathlib
import Definitions.hex_ca.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSmoothDetPair
import Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsCellOfIsSubquotient
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_b2.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JacquetHomLeviTgtBound
import Theorems.hex_47.hex_ec.Thm_GlobalTheory_IndLineGL_isGLIndMap_proportional

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.SmGL GlobalTheory.PRep GlobalTheory.IndLineGL
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.IndLineGL
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.IndLineGL
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    (n m : ℕ) (e : (Σ i : Fin 3, Fin (blk3 m i)) ≃ Fin n) (P P₁ : Type) [AddCommGroup P] [Module ℂ P]
    [AddCommGroup P₁] [Module ℂ P₁] (π : Representation ℂ (GL (Fin n) k) P)
    (σ₁ : Representation ℂ (GL (Fin m) k) P₁) (ξ₁ ξ₂ : kˣ →* ℂˣ),
    HomLeOne (jacU e π) (leviTgt σ₁ ξ₁ ξ₂) →
    ∀ A A' : P →ₗ[ℂ] (GL (Fin n) k → P₁), IsGLIndMap e π σ₁ ξ₁ ξ₂ A → IsGLIndMap e π σ₁ ξ₁ ξ₂ A' →
      A = 0 ∨ ∃ c : ℂ, A' = c • A := fun k _ _ _ _ => isGLIndMap_proportional
end GlobalTheory.IndLineGL
