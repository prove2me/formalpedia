-- Prove2me | solution 1 for GlobalTheory.T.unit_log_orthogonal_weight_constant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T02:21:20.355273+00:00
-- url     : https://prove2.me/submissions/f73b0322-be4e-43ca-b042-0439ab113632

import Mathlib
import Definitions.hex_8f.hex_14.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_UnitLogOrthogonalWeightConstant
import Mathlib
import Definitions.hex_32.hex_fc.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_UnitLogOrthogonalWeightConstantStatement
import Theorems.hex_43.hex_b0.Thm_GlobalTheory_CompanionTheory_Ar_Giv_const_of_orthogonal_log_units


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F : Type) [Field F] [NumberField F] (m : (F →+* ℂ) → ℝ), (∀ sg, m (ComplexEmbedding.conjugate sg) = m sg) → (∀ θ : (𝓞 F)ˣ, ∑ sg : F →+* ℂ, Real.log ‖sg ((θ : 𝓞 F) : F)‖ * m sg = 0) → ∀ sg sg', m sg = m sg' := by
  first | exact @GlobalTheory.CompanionTheory.Ar.Giv.const_of_orthogonal_log_units | exact GlobalTheory.CompanionTheory.Ar.Giv.const_of_orthogonal_log_units | (intros; apply GlobalTheory.CompanionTheory.Ar.Giv.const_of_orthogonal_log_units <;> assumption)
end _root_.GlobalTheory.T
