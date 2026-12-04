-- Prove2me | solution 1 for P2M_GlobalTheory_CompanionTheory_AdjQuot_HasNGQuot_ind__right_b470984e205c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T08:08:00.202489+00:00
-- url     : https://prove2.me/submissions/63e8b5a7-d035-4d46-8c80-4eb4addb6083

import Mathlib
import Definitions.hex_79.hex_6d.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_SegmentCuspLines_ProdIrrFiniteLength
import Definitions.hex_eb.hex_85.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_GeometricLemmaFiltration
import Definitions.hex_70.hex_96.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ParabolicInductionInStagesProductOfProducts
import Definitions.hex_2d.hex_be.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ParabolicInductionPreservesSubquotient
import Definitions.hex_74.hex_08.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsIrreducibleSubquotientTwoBlockConstituents
import Definitions.hex_ae.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsIrreducibleSecondFactorOfIrreducibleProduct
import Definitions.hex_32.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NontrivialTwJacquetOfSurjective
import Definitions.hex_70.hex_12.Def_CompanionTheory_AutomorphicTheory_HeckeStandardModules_EqZeroOfCompAt
import Definitions.hex_85.hex_a1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdjacentQuotientOfTwoSegment
import Theorems.hex_a6.hex_5d.Thm_GlobalTheory_CompanionTheory_AdjQuot_parIndMap_surjective
import Theorems.hex_34.hex_55.Thm_GlobalTheory_CompanionTheory_AdjQuot_isSmooth_levi
import Theorems.hex_17.hex_f4.Thm_P2M_GlobalTheory_CompanionTheory_AdjQuot_nontrivial_ind__3d121ceffb8f
import Theorems.hex_8e.hex_57.Thm_P2M_GlobalTheory_CompanionTheory_AdjQuot_isGeneric_ind__iff_859e36078b41
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_37.hex_81.Thm_GlobalTheory_LocGL_HasSupport_isSmooth
import Theorems.hex_d3.hex_fd.Thm_GlobalTheory_SmGL_IsSubquotient_isSmooth
import Theorems.hex_85.hex_54.Thm_GlobalTheory_SmGL_IsSubquotient_of_surjective
import Theorems.hex_85.hex_8c.Thm_GlobalTheory_SmGL_JacquetFiniteLength_two


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.SplitWeil GlobalTheory.ProdReorder
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.AdjQuot
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {V U W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]
  {r t N : ℕ}
namespace GlobalTheory.CompanionTheory.AdjQuot
namespace HasNGQuot
theorem _root_.solution (hG : GlobalTheory.BZSeg.GenericProdIff k) (e : r + t = N)
    {π : Representation ℂ (GL (Fin t) k) V} (A : Representation ℂ (GL (Fin r) k) U) (hπ : IsSmooth π)
    (hA : IsSmooth A) [Nontrivial U] (h : HasNGQuot π) : HasNGQuot (ind₂ (stdSum e) (extTensor A π)) := by
  obtain ⟨W, _, _, τ, f, hf, hW, hτ⟩ := h
  have hτs : IsSmooth τ := (IsSubquotient.of_surjective f hf).isSmooth hπ
  refine ⟨_, _, _, ind₂ (stdSum e) (extTensor A τ),
    parIndMap (two (stdSum e)) (compMap (GlobalTheory.ParIndExact.extTensorMapRight A f) _),
    parIndMap_surjective _ (isSmooth_levi A π hA hπ) _ (LinearMap.lTensor_surjective U hf),
    nontrivial_ind₂ e A τ hA hτs, fun hg => hτ ((isGeneric_ind₂_iff hG e A τ hA hτs).1 hg).2⟩
end HasNGQuot
end GlobalTheory.CompanionTheory.AdjQuot
