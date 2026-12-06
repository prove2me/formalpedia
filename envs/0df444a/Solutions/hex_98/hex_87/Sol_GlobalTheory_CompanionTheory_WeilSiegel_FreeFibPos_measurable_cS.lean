-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WeilSiegel.FreeFibPos.measurable_cS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T03:45:00.239136+00:00
-- url     : https://prove2.me/submissions/f8ef19c9-7708-4bb6-ae21-a269de41d13b

import Mathlib
import Definitions.hex_03.hex_df.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianFormPrimitiveVectorPairingStatement
import Definitions.hex_84.hex_08.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuotientMeasureByInvariantSubgroupStatement
import Definitions.hex_ee.hex_a1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DisintegrationHaarBaseStatement
import Definitions.hex_26.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HypOneZeroZero
import Definitions.hex_b8.hex_9e.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_HermitianMatricesLocallyCompactBorel
import Definitions.hex_db.hex_3b.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_WittExtensionArtinianRingStatement
import Definitions.hex_b6.hex_65.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LinearlyIndependentFramesOpen
import Definitions.hex_fe.hex_a5.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_UnitsOpenEmbeddingLocalTensorStatement
import Definitions.hex_0f.hex_29.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_TensorLocallyCompactRingStatement
import Definitions.hex_08.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankOneFibreMeasureLocal
import Theorems.hex_8f.hex_9e.Thm_GlobalTheory_CompanionTheory_WeilSiegel_FreeFibPos_continuous_bet
import Theorems.hex_a7.hex_1a.Thm_GlobalTheory_CompanionTheory_WeilSiegel_FreeFibPos_measurable_ringInverse
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_85.hex_9f.Thm_GlobalTheory_CompanionTheory_SW_WittE_IsIsom_comp
import Theorems.hex_4e.hex_8a.Thm_GlobalTheory_Cont_CoeffAt_const_mul
import Theorems.hex_bc.hex_a4.Thm_GlobalTheory_Cont_ValueAt_const_mul
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_33.hex_4f.Thm_PI_VolStabSW_HasDens_const_mul
import Theorems.hex_f1.hex_54.Thm_PI_VolStabS_HasDens_const_mul
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
open GlobalTheory.CompanionTheory.WeilSiegel.Frame GlobalTheory.CompanionTheory.WeilSiegel.Free
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WeilSiegel GlobalTheory.CompanionTheory.WeilSiegel.FreeFibPos
variable {K : Type} [CommRing K] [TopologicalSpace K] [IsTopologicalRing K] [LocallyCompactSpace K]
  [SecondCountableTopology K] [T2Space K] [MeasurableSpace K] [BorelSpace K]
namespace GlobalTheory.CompanionTheory.WeilSiegel.FreeFibPos
theorem _root_.solution (hU : IsOpenEmbedding (Units.val : Kˣ → K)) {s : K →+* K}
    (hsc : Continuous s) {M : ℕ} (J : Matrix (Fin M) (Fin M) K) (x : Fin M → K) (h r : K) :
    Measurable (cS s J x h r) :=
  ((measurable_ringInverse hU).comp (hsc.comp (continuous_bet s J x)).measurable).const_mul _
end GlobalTheory.CompanionTheory.WeilSiegel.FreeFibPos
