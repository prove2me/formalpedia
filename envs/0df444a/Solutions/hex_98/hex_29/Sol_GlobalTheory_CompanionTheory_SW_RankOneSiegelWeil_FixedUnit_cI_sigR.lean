-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SW.RankOneSiegelWeil.FixedUnit.cI_sigR
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T23:37:17.556658+00:00
-- url     : https://prove2.me/submissions/b19c23bb-0a66-4a63-9ef2-ee0a4304d75b

import Mathlib
import Definitions.hex_a7.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OfE
import Definitions.hex_77.hex_15.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalHaarScalingByUnitStatement
import Definitions.hex_22.hex_71.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InfiniteAdeleHaarScalingTotallyRealStatement
import Definitions.hex_17.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalHaarScalingTensorUnitsStatement
import Definitions.hex_d9.hex_20.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticePreservedCofinitelyByUnitStatement
import Definitions.hex_52.hex_ab.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StandardLatticeMeasureEqOneStatement
import Definitions.hex_2b.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankOneThetaIntegralRayLimit
import Theorems.hex_4f.hex_f2.Thm_GlobalTheory_CompanionTheory_SW_RankOneSiegelWeil_FixedUnit_map_sigR
import Theorems.hex_aa.hex_8c.Thm_GlobalTheory_CompanionTheory_SW_EulerDens_map_sigR
import Theorems.hex_70.hex_c0.Thm_GlobalTheory_Mem_VolSplit_map_sigR
import Theorems.hex_7b.hex_d7.Thm_GlobalTheory_UnitaryGlue_map_sigR


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology Filter PositivityTheory.Rg.Base1 GroundTheory.Global GlobalTheory.CompanionTheory.SW.RankOneSiegelWeil
open scoped TensorProduct ENNReal NNReal Matrix Classical
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.RankOneSiegelWeil GlobalTheory.CompanionTheory.SW.RankOneSiegelWeil.FixedUnit
open GlobalTheory.CompanionTheory.SW.WBox (cK eW)
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E]
namespace GlobalTheory.CompanionTheory.SW.RankOneSiegelWeil.FixedUnit
theorem _root_.solution (σ : E →ₐ[F] E) (x : AF F ⊗[F] E) : cI (sigR (AF F) σ x) = sigR (Ainf F) σ (cI x) :=
  map_sigR σ _ x
end GlobalTheory.CompanionTheory.SW.RankOneSiegelWeil.FixedUnit
