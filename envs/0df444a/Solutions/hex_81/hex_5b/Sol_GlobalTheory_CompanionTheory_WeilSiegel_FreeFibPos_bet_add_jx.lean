-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WeilSiegel.FreeFibPos.bet_add_jx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T03:26:58.742419+00:00
-- url     : https://prove2.me/submissions/dd3cde45-1ddb-4070-8915-1d4ef29619e4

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
import Theorems.hex_d9.hex_d7.Thm_GlobalTheory_CompanionTheory_WeilSiegel_FreeFibPos_hf_add_right
import Theorems.hex_08.hex_41.Thm_GlobalTheory_CompanionTheory_WeilSiegel_FreeFibPos_hf_smul_right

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
variable {K : Type} [CommRing K] (s : K →+* K) {M : ℕ} (J : Matrix (Fin M) (Fin M) K)
  (x : Fin M → K)
variable {s J x}
namespace GlobalTheory.CompanionTheory.WeilSiegel.FreeFibPos
theorem _root_.solution (hxx : hform s J x x = 0) (Y : Fin 1 → Fin M → K) (a : K) :
    bet s J x (Y + jx x a) = bet s J x Y := by
  show hform s J x (Y 0 + a • x) = hform s J x (Y 0)
  rw [hf_add_right, hf_smul_right, hxx, mul_zero, add_zero]
end GlobalTheory.CompanionTheory.WeilSiegel.FreeFibPos
