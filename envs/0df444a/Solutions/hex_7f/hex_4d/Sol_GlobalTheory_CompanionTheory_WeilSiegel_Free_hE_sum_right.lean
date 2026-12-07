-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WeilSiegel.Free.hE_sum_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-07T18:53:15.877483+00:00
-- url     : https://prove2.me/submissions/a27c8c81-86f8-4a82-94bd-87a94d87a93b

import Mathlib
import Definitions.hex_a1.hex_92.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TrMMemFramesEIff
import Definitions.hex_26.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HypOneZeroZero
import Definitions.hex_94.hex_b0.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_CoordinateHaarMeasure
import Definitions.hex_8a.hex_bb.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_SplitAnisotropic
import Definitions.hex_16.hex_cc.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_HermitianOneByOneIsScalar
import Definitions.hex_c4.hex_e3.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_SiegelWeilMeasureOfCongruentForm
import Definitions.hex_9f.hex_47.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_SiegelWeilMeasureOfCongruentTarget
import Definitions.hex_5a.hex_96.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_BlockOneDetHermitianGram
import Definitions.hex_9e.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SiegelWeilFreeOfCongruentFormStatement
import Definitions.hex_47.hex_20.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SiegelWeilFreeOfCongruentMatrixStatement
import Definitions.hex_f0.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SiegelWeilFreeExtendByScalarBlockStatement
import Definitions.hex_a7.hex_e9.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeil_ArchimedeanSiegelWeil_PlaceIntegrals_ZeroBlockCoefficientRankIncreaseStatement
import Definitions.hex_6d.hex_63.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SiegelWeilFreeZeroRankOneOfThreeLeStatement
import Definitions.hex_2a.hex_1c.Def_Development_WeilBound_CoreStatements_ThetaDilations_ContinuousPm
import Definitions.hex_29.hex_f8.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeil_ArchimedeanSiegelWeil_PlaceIntegrals_SiegelWeilFreeOfBlockNonemptyFrames
import Theorems.hex_18.hex_e4.Thm_GlobalTheory_CompanionTheory_WeilSiegel_Free_hLin_apply
import Theorems.hex_ee.hex_31.Thm_GlobalTheory_CompanionTheory_SW_GoodMass_hE_smul_right
import Theorems.hex_b0.hex_e2.Thm_GlobalTheory_CompanionTheory_SW_HypSplit_hLin_apply
import Theorems.hex_ac.hex_c8.Thm_GlobalTheory_CompanionTheory_SW_WittIso_hE_smul_right
import Theorems.hex_b8.hex_a2.Thm_GlobalTheory_CompanionTheory_WeilSiegel_HypStep_WittOne_hE_smul_right
import Theorems.hex_bb.hex_a3.Thm_GlobalTheory_InertSign_hE_smul_right
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.CompanionTheory.SW.HypSplit.hLin_apply



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WeilSiegel GlobalTheory.CompanionTheory.WeilSiegel.Free
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
open GlobalTheory.CompanionTheory.WeilSiegel.Frame
variable {F E : Type} [Field F] [Field E] [Algebra F E]
namespace GlobalTheory.CompanionTheory.WeilSiegel.Free
theorem _root_.solution (σ : E →ₐ[F] E) {M : ℕ} {ι : Type} (J : Matrix (Fin M) (Fin M) E)
    (x : Fin M → E) (s : Finset ι) (c : ι → E) (y : ι → Fin M → E) :
    hE σ J x (∑ k ∈ s, c k • y k) = ∑ k ∈ s, c k * hE σ J x (y k) := by
  rw [← hLin_apply, map_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [hLin_apply, hE_smul_right]
end GlobalTheory.CompanionTheory.WeilSiegel.Free
