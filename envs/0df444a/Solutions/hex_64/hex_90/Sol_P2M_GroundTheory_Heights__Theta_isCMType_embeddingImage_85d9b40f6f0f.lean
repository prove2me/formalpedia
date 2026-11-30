-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Theta_isCMType_embeddingImage_85d9b40f6f0f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:58:47.113227+00:00
-- url     : https://prove2.me/submissions/1c1d8f25-fb8d-4733-b430-a31620230236

import Mathlib
import Definitions.hex_c3.hex_57.Def_GroundTheory_GlobalFields_TateThesis_HeckeChar
import Definitions.hex_39.hex_95.Def_GroundTheory_GlobalFields_IdeleGroups_IdeleNorms_BaseChange
import Definitions.hex_c8.hex_1b.Def_GroundTheory_GlobalFields_IdeleGroups_GaloisOnAdeles_Places
import Definitions.hex_f7.hex_25.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_UnitLevels_KrFieldExample
import Definitions.hex_df.hex_67.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_UnitLevels_KrCharsStatements
import Theorems.hex_5b.hex_28.Thm_P2M_GroundTheory_Heights__Theta_mem_embeddingImage_iff_926073bff515

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Theta
open NumberField NumberField.InfinitePlace IsDedekindDomain ComplexConjugate
open GroundTheory.Global GroundTheory.Global.AdeleBaseChange
open scoped NumberField.AdeleRing nonZeroDivisors
variable {F E : Type*} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GroundTheory.Heights₂.Theta
theorem _root_.solution [IsTotallyComplex E] : IsCMType (embeddingImage E) := by
  intro σ
  rw [mem_embeddingImage_iff, mem_embeddingImage_iff, mk_conjugate_eq]
  have hσ : ComplexEmbedding.conjugate σ ≠ σ := IsTotallyComplex.complexEmbedding_not_isReal σ
  rcases embedding_mk_eq σ with h | h
  · rw [h]
    exact ⟨fun _ h' ↦ hσ h'.symm, fun _ ↦ rfl⟩
  · rw [h]
    exact ⟨fun h' ↦ absurd h' hσ, fun h' ↦ absurd rfl h'⟩
end GroundTheory.Heights₂.Theta
