-- Prove2me | solution 2 for GlobalTheory.T.exists_numberField_containing_coefficientData
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-05T22:22:54.06225+00:00
-- url     : https://prove2.me/submissions/9b086bad-dbca-4bb9-b4a1-a9d46d4a6587

import Mathlib
import Definitions.hex_d7.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNumberFieldContainingCoefficientData
import Definitions.hex_ae.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetRefinement
import Definitions.hex_7f.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNumberFieldContainingCoefficientDataStatement
import Theorems.hex_47.hex_84.Thm_GlobalTheory_ColNorms_ExField_exists_field_holdsData


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker GlobalTheory.IndefiniteRowSideFullHecke.PlaceLogThetaBounds GlobalTheory.ColNorms
open scoped ComplexOrder
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (cc : Ideal (𝓞 D.host.K)) (dl : ℂ) (B : Base D cc dl) (cD : D.what₂.Tau → ℂ) (K : Type) [Field K] [NumberField K] (σ₀ : K →+* ℂ) (R : Ranks), StandardLatticesGL3.Crv D cc dl → IsDgen D cD → (∀ i < R.m, ∃ M : IntermediateField ℚ ℂ, FiniteDimensional ℚ M ∧ TaylorLogMetric.CoefIn D (B.thZero (R.N i) (R.N (i + 1))) M) → ∃ M : IntermediateField ℚ ℂ, FiniteDimensional ℚ M ∧ ThetaFieldData B cD σ₀ R M := by
  first | exact @GlobalTheory.ColNorms.ExField.exists_field_holdsData | exact GlobalTheory.ColNorms.ExField.exists_field_holdsData | (intros; apply GlobalTheory.ColNorms.ExField.exists_field_holdsData <;> assumption)
end _root_.GlobalTheory.T
