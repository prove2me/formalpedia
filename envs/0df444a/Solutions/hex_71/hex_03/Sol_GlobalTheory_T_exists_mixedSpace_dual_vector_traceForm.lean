-- Prove2me | solution 1 for GlobalTheory.T.exists_mixedSpace_dual_vector_traceForm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T14:27:37.592347+00:00
-- url     : https://prove2.me/submissions/fc859c24-1d61-4204-9b5b-b3402eaf1ad3

import Mathlib
import Definitions.hex_e1.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMixedSpaceDualVectorTraceForm
import Mathlib
import Definitions.hex_ac.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsContOnOfLocal
import Definitions.hex_24.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdeleJoinZero
import Definitions.hex_de.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMixedSpaceDualVectorTraceFormStatement
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_bf.hex_ae.Thm_GlobalTheory_dualform


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsDedekindDomain NumberField
open scoped Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F : Type) [Field F] [NumberField F] (κ : Type) [Fintype κ] (ℓ : mixedEmbedding.mixedSpace F →ₗ[ℝ] ℝ),
    (∀ z : mixedEmbedding.mixedSpace F, z ≠ 0 → ∃ u, ℓ (z * u) ≠ 0) →
    ∀ lam : (κ → mixedEmbedding.mixedSpace F) →ₗ[ℝ] ℝ, ∃ u : κ → mixedEmbedding.mixedSpace F,
      ∀ x, ℓ (∑ k, x k * u k) = lam x := by
  first | exact @GlobalTheory.dualform | exact GlobalTheory.dualform | (intros; apply GlobalTheory.dualform <;> assumption)
end _root_.GlobalTheory.T
