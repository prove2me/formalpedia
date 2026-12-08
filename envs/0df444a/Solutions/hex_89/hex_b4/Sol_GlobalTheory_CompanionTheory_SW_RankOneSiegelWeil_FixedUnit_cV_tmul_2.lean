-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.SW.RankOneSiegelWeil.FixedUnit.cV_tmul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T00:17:31.719587+00:00
-- url     : https://prove2.me/submissions/a455ced8-bde9-497b-bff3-32838e3ffb94

import Mathlib
import Definitions.hex_a7.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OfE
import Definitions.hex_77.hex_15.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalHaarScalingByUnitStatement
import Definitions.hex_22.hex_71.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InfiniteAdeleHaarScalingTotallyRealStatement
import Definitions.hex_17.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalHaarScalingTensorUnitsStatement
import Definitions.hex_d9.hex_20.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticePreservedCofinitelyByUnitStatement
import Definitions.hex_52.hex_ab.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StandardLatticeMeasureEqOneStatement
import Definitions.hex_2b.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankOneThetaIntegralRayLimit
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
theorem solution (v : HeightOneSpectrum (𝓞 F)) (a : AF F) :
    cV (E := E) v (a ⊗ₜ[F] (1 : E)) = a.2 v ⊗ₜ[F] (1 : E) := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
