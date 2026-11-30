-- Prove2me | solution 1 for GlobalTheory.T.exists_capitulation_field_size
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T08:15:19.04448+00:00
-- url     : https://prove2.me/submissions/28a58d7b-4acd-46ff-9027-0b068cd6ce02

import Mathlib
import Definitions.hex_31.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsCapitulationFieldSize
import Definitions.hex_83.hex_74.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_FiniteDimensionalOfSz
import Definitions.hex_f9.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsCapitulationFieldSizeStatement
import Theorems.hex_1a.hex_a2.Thm_GlobalTheory_FieldSize_exists_sz_typeNorm_principal


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.FieldSize
open scoped IntermediateField nonZeroDivisors
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] [IsGalois ℚ E] (r : (E →+* ℂ) → ℕ) (n : ℕ), (∀ τ, r τ + r (ComplexEmbedding.conjugate τ) = n) → ∀ (F : IntermediateField ℚ ℂ) (a b : ℝ), Sz F a b → (∀ (τ : E →+* ℂ) x, τ x ∈ F) → ∃ F' : IntermediateField ℚ ℂ, F ≤ F' ∧ Sz F' (a + Real.log (classNumber E)) (b + Real.log (classNumber E)) ∧ ∀ (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K], F' ≤ K → ∀ 𝔞 : Ideal (𝓞 E), 𝔞 ≠ ⊥ → ∃ β : K, β ≠ 0 ∧ Submodule.span (𝓞 K) {β} = ∏ τ : E →+* ℂ, Submodule.span (𝓞 K) {x : K | ∃ a ∈ 𝔞, (x : ℂ) = τ (a : E)} ^ r τ ∧ ∀ σ : K →+* ℂ, ‖σ β‖ ^ 2 = (Ideal.absNorm 𝔞 : ℝ) ^ n := by
  first | exact @GlobalTheory.FieldSize.exists_sz_typeNorm_principal | exact GlobalTheory.FieldSize.exists_sz_typeNorm_principal | (intros; apply GlobalTheory.FieldSize.exists_sz_typeNorm_principal <;> assumption)
end _root_.GlobalTheory.T
