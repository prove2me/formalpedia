-- Prove2me | solution 1 for P2M_GlobalTheory_CompanionTheory_AdjQuot_isGeneric_ind__iff_859e36078b41
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T03:08:25.34413+00:00
-- url     : https://prove2.me/submissions/a7fbe0a5-ce75-4aea-94fb-79b38f42b88b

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
import Theorems.hex_70.hex_0b.Thm_GlobalTheory_CompanionTheory_AdjQuot_isGeneric_fam_iff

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
theorem _root_.solution (hG : GlobalTheory.BZSeg.GenericProdIff k) (e : r + t = N)
    (A : Representation ℂ (GL (Fin r) k) V) (C : Representation ℂ (GL (Fin t) k) U) (hA : IsSmooth A)
    (hC : IsSmooth C) : IsGeneric (ind₂ (stdSum e) (extTensor A C)) ↔ IsGeneric A ∧ IsGeneric C :=
  isGeneric_fam_iff hG (d := deg2 r t) (X := fun a => (fam2 ⟨V, A⟩ ⟨U, C⟩ a).V)
    (fun a => (fam2 ⟨V, A⟩ ⟨U, C⟩ a).ρ) (Fin.forall_fin_two.2 ⟨hA, hC⟩) e
end GlobalTheory.CompanionTheory.AdjQuot
