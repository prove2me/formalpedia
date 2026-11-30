-- Prove2me | solution 1 for GlobalTheory.T.exists_complexEndomorphism_eq_on_countable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T04:45:13.543369+00:00
-- url     : https://prove2.me/submissions/db158284-b526-40cc-81a5-2aa8980cbaef

import Mathlib
import Definitions.hex_f0.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsComplexEndomorphismEqOnCountable
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_44.hex_52.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DifferentiableComb
import Definitions.hex_2a.hex_53.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsComplexEndomorphismEqOnCountableStatement
import Theorems.hex_74.hex_70.Thm_GlobalTheory_GalTheta_exists_top_embedding_eq_on_countable


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum GlobalTheory.GalTheta
open scoped BigOperators
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (M : IntermediateField ℚ ℂ) (ρ : M →ₐ[ℚ] ℂ) (S : Set ℂ), S.Countable → ∃ σ : (⊤ : IntermediateField ℚ ℂ) →ₐ[ℚ] ℂ, ∀ x ∈ S, x ∈ M → cj ⊤ σ x = cj M ρ x := by
  first | exact @GlobalTheory.GalTheta.exists_top_embedding_eq_on_countable | exact GlobalTheory.GalTheta.exists_top_embedding_eq_on_countable | (intros; apply GlobalTheory.GalTheta.exists_top_embedding_eq_on_countable <;> assumption)
end _root_.GlobalTheory.T
