-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ParCocompact.Centralizer.isCompact_mem_unitary_trHom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T10:40:46.037806+00:00
-- url     : https://prove2.me/submissions/3b889932-fde4-468e-b55f-289917f4bcff

import Mathlib
import Definitions.hex_3e.hex_3d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnipMinSubsetMinParOne
import Definitions.hex_0c.hex_12.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CvecSurjective
import Definitions.hex_96.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModerateGrowthOfHasCompactSupport
import Definitions.hex_cb.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CommutantClosedSubgroupCompactQuotient
import Theorems.hex_14.hex_7c.Thm_GlobalTheory_CompanionTheory_ParCocompact_Centralizer_isCompact_setOf_trHom_mem
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxSynthPendingDepth 1
noncomputable section
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet PositivityTheory.ThKR GlobalTheory.CompanionTheory.RedCov GlobalTheory.CompanionTheory.ParCocompact
open Formalism.UG (cT)
open scoped TensorProduct NNReal ENNReal NumberField.AdeleRing
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ParCocompact GlobalTheory.CompanionTheory.ParCocompact.Centralizer
open GroundTheory.Automorphic GroundTheory.Automorphic.Anisotropic
variable {K E : Type} [Field K] [NumberField K] [CommRing E] [Algebra K E] [Algebra.IsQuadraticExtension K E]
variable {ι : Type} [Fintype ι] [DecidableEq ι] (H : Matrix ι ι E)
local notation "𝒩'" => Fintype.card (ι × Fin (Module.finrank K E))
attribute [local instance] tensorTopology finite_of_isQuadraticExtension isModuleTopology_tensor
  isTopologicalRing_tensor
namespace GlobalTheory.CompanionTheory.ParCocompact.Centralizer
theorem _root_.solution (hH : IsUnit H.det) {C : Set (GL (Fin 𝒩') 𝔸[K])} (hC : IsCompact C) :
    IsCompact {w : GL ι (𝔸[K] ⊗[K] E) | w ∈ unitaryPoints K E H 𝔸[K] ∧
      trHom (Module.finBasis K E) 𝔸[K] w ∈ C} := by
  have h := (isCompact_setOf_trHom_mem H hH hC).image continuous_subtype_val
  convert h using 1
  ext w
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨⟨w, h1⟩, h2, rfl⟩
  · rintro ⟨v, h2, rfl⟩
    exact ⟨v.2, h2⟩
end GlobalTheory.CompanionTheory.ParCocompact.Centralizer
