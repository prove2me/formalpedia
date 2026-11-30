-- Prove2me | solution 1 for GlobalTheory.AdelicU.exists_isRestrictedProd_of_haar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T19:49:25.992713+00:00
-- url     : https://prove2.me/submissions/cb918991-48ea-4fb6-8d94-b6924367322d

import Mathlib
import Definitions.hex_9d.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HermitianSpaceBaseLatticeEqFrameLattice
import Definitions.hex_80.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsOpenIsCompactLevelOffFinEmpty
import Definitions.hex_57.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EventuallyAlgebraMapMemIntegers
import Definitions.hex_5c.hex_d2.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsUniqueIsProdMeasureFinAway
import Definitions.hex_a2.hex_b6.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsFinsetOfEventually
import Definitions.hex_e7.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsRestrictedProdFinAwayIffIsProdMeasureFinAway
import Theorems.hex_8b.hex_d4.Thm_GlobalTheory_AdelicU_isRestrictedProd_iff_isProdMeasure
import Theorems.hex_2c.hex_8d.Thm_GlobalTheory_AdelicU_exists_isProdMeasure_of_haar


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AdelicU
open scoped TensorProduct ENNReal NNReal
open NumberField IsDedekindDomain MeasureTheory MeasureTheory.Measure Filter Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.RestrMeas
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E)
variable (L : Submodule (𝓞 E) (Fin n → E))
variable [Submodule.IsLattice E L]
namespace GlobalTheory.AdelicU
theorem _root_.solution (μ : Measure (GAd σ J)) [μ.IsHaarMeasure] :
    ∃ μa, IsRestrictedProd σ J L μa (haarLoc σ J L) μ := by
  obtain ⟨μa, h⟩ := exists_isProdMeasure_of_haar L μ
  exact ⟨μa, isRestrictedProd_iff_isProdMeasure.2 h⟩
end GlobalTheory.AdelicU
