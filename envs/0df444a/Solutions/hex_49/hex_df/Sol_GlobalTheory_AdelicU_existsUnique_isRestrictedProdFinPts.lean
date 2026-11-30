-- Prove2me | solution 1 for GlobalTheory.AdelicU.existsUnique_isRestrictedProdFinPts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T19:42:26.888718+00:00
-- url     : https://prove2.me/submissions/091305b2-30a2-4340-9091-f3ea33c94eb9

import Mathlib
import Definitions.hex_9d.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HermitianSpaceBaseLatticeEqFrameLattice
import Definitions.hex_80.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsOpenIsCompactLevelOffFinEmpty
import Definitions.hex_57.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EventuallyAlgebraMapMemIntegers
import Definitions.hex_5c.hex_d2.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsUniqueIsProdMeasureFinAway
import Definitions.hex_a2.hex_b6.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsFinsetOfEventually
import Definitions.hex_e7.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsRestrictedProdFinAwayIffIsProdMeasureFinAway
import Theorems.hex_eb.hex_4c.Thm_GlobalTheory_AdelicU_restrGroup_finPts
import Theorems.hex_93.hex_f6.Thm_GlobalTheory_RestrMeas_IsRestrGroup_existsUnique_isHaarProd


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
variable (S : Finset (HeightOneSpectrum (𝓞 F))) (μa : ∀ w, Measure (GArch σ J w)) (μf : ∀ v, Measure (GLoc σ J v))
  (νf : ∀ v : {v // v ∉ S}, Measure (GLoc σ J v)) [∀ w, (μa w).IsHaarMeasure] [∀ v, (μf v).IsHaarMeasure]
  [∀ v, (νf v).IsHaarMeasure]
namespace GlobalTheory.AdelicU
theorem _root_.solution (h : ∀ᶠ v in cofinite, μf v (stabLoc σ J L v) = 1) :
    ∃! μ, IsRestrictedProdFinPts σ J L μf μ := (restrGroup_finPts σ J L).existsUnique_isHaarProd (fun w => w.elim) μf (ha := fun w => w.elim) h
end GlobalTheory.AdelicU
