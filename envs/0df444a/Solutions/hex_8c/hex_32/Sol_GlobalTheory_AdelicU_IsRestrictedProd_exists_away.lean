-- Prove2me | solution 1 for GlobalTheory.AdelicU.IsRestrictedProd.exists_away
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T19:53:13.051502+00:00
-- url     : https://prove2.me/submissions/d8afd8a1-ac95-4d91-ae80-62ddae167a7b

import Mathlib
import Definitions.hex_9d.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HermitianSpaceBaseLatticeEqFrameLattice
import Definitions.hex_80.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsOpenIsCompactLevelOffFinEmpty
import Definitions.hex_57.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EventuallyAlgebraMapMemIntegers
import Definitions.hex_5c.hex_d2.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsUniqueIsProdMeasureFinAway
import Definitions.hex_a2.hex_b6.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsFinsetOfEventually
import Definitions.hex_e7.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsRestrictedProdFinAwayIffIsProdMeasureFinAway
import Theorems.hex_44.hex_80.Thm_GlobalTheory_AdelicU_IsRestrictedProd_haar_arch
import Theorems.hex_38.hex_65.Thm_GlobalTheory_AdelicU_IsRestrictedProd_haar_loc
import Theorems.hex_35.hex_f5.Thm_GlobalTheory_AdelicU_IsRestrictedProd_eventually_eq_one
import Theorems.hex_1e.hex_f6.Thm_GlobalTheory_AdelicU_existsUnique_isRestrictedProdAway
import Theorems.hex_ab.hex_19.Thm_GlobalTheory_AdelicU_IsRestrictedProd_map_atAway
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map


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
variable {σ J L} {S : Finset (HeightOneSpectrum (𝓞 F))} {μa : ∀ w, Measure (GArch σ J w)}
  {μf : ∀ v, Measure (GLoc σ J v)} {νf : ∀ v : {v // v ∉ S}, Measure (GLoc σ J v)} {μ μ' : Measure (GAd σ J)}
namespace GlobalTheory.AdelicU
namespace IsRestrictedProd
theorem _root_.solution (h : IsRestrictedProd σ J L μa μf μ) (S : Finset (HeightOneSpectrum (𝓞 F))) :
    ∃ ν, IsRestrictedProdAway σ J L S μa (fun v => μf v) ν ∧
      μ.map (atAwayContEquiv σ J S) = (Measure.pi fun v : S => μf v).prod ν := by
  have := h.haar_arch
  have := h.haar_loc
  obtain ⟨ν, hν, -⟩ := existsUnique_isRestrictedProdAway σ J L S μa (fun v => μf v)
    (Subtype.val_injective.tendsto_cofinite.eventually (p := fun v => μf v (stabLoc σ J L v) = 1)
      h.eventually_eq_one)
  exact ⟨ν, hν, h.map_atAway hν⟩
end IsRestrictedProd
end GlobalTheory.AdelicU
