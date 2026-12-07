-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SegUniq.exists_ne_zero_of_surjective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:39:40.444269+00:00
-- url     : https://prove2.me/submissions/0936c579-047d-436d-9ec8-70dad768da36

import Mathlib
import Definitions.hex_5e.hex_58.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ZelevinskyJacquet_FineJacquetModules_SegDefs
import Definitions.hex_9f.hex_f1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IrreducibleAdmissibleGL_69e19a0de021488a
import Definitions.hex_bf.hex_78.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_SegmentRepresentation
import Definitions.hex_97.hex_18.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_JacquetModuleFiniteLength
import Definitions.hex_5c.hex_46.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetMultiplicityPos
import Definitions.hex_b2.hex_c4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SupportSubschemeEmbeddingStatement
import Definitions.hex_7f.hex_d5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FrobeniusReciprocityNonzeroStatement
import Definitions.hex_0f.hex_75.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsSocleSegmentProductStatement
import Definitions.hex_c9.hex_b6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsSegmentRepresentationStatement
import Definitions.hex_8c.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FineJacquetLengthOneStatement
import Definitions.hex_c3.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FineJacquetSegmentLengthTwoStatement
import Definitions.hex_0f.hex_76.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FineJacquetSegmentInductionStatement
import Definitions.hex_9d.hex_e4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetMultiplicityConcatStatement
import Definitions.hex_8b.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeviIrreducibleTensorDecompositionStatement
import Definitions.hex_4c.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IrreducibleSubSegmentProduct
import Theorems.hex_0b.hex_49.Thm_GlobalTheory_BI_nontrivial_of_isIrreducible
import Theorems.hex_23.hex_3a.Thm_GlobalTheory_SmGL_Model_nontrivial_of_isIrreducible


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult Zc Zc.Seg
open GlobalTheory.Parabolic (Embeds)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SegUniq
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.CompanionTheory.SegUniq
theorem _root_.solution {G V W : Type} [Group G] [AddCommGroup V] [Module ℂ V] [AddCommGroup W]
    [Module ℂ W] {ρ : Representation ℂ G V} {σ : Representation ℂ G W} (hσ : σ.IsIrreducible)
    (φ : ρ.IntertwiningMap σ) (hφ : Function.Surjective φ) : ∃ v, φ v ≠ 0 := by
  haveI := Model.nontrivial_of_isIrreducible hσ
  obtain ⟨u, hu⟩ := exists_ne (0 : W)
  obtain ⟨v, rfl⟩ := hφ u
  exact ⟨v, hu⟩
end GlobalTheory.CompanionTheory.SegUniq
