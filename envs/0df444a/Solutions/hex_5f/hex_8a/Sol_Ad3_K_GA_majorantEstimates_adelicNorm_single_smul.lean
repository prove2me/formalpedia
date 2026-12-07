-- Prove2me | solution 1 for Ad3.K.GA.majorantEstimates.adelicNorm_single_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:19:20.738615+00:00
-- url     : https://prove2.me/submissions/2f7d1bf7-10ed-4232-9649-aeca519053aa

import Definitions.hex_e2.hex_68.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteAdelicGaussians_UpperRightUnipotentInvariance
import Definitions.hex_ba.hex_80.Def_GroundTheory_AutomorphicForms_ReductionFinite
import Definitions.hex_68.hex_ce.Def_GroundTheory_AutomorphicForms_ReductionMahler
import Definitions.hex_ce.hex_34.Def_GroundTheory_GlobalFields_TateThesis_AdelePoissonUniform
import Definitions.hex_e8.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SummableLatticeHeightSeriesStatement
import Definitions.hex_ba.hex_c5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactColumnsNormLowerBoundStatement
import Definitions.hex_67.hex_bb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ImaginaryQuadraticAdelicNormBoundStatement
import Definitions.hex_96.hex_91.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuotientEqOfBottomRowDetAltBis
import Definitions.hex_ad.hex_95.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerNormDiagonalReductionAltBis
import Definitions.hex_9e.hex_15.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralOfIntegralFiniteAdeleStatement
import Definitions.hex_09.hex_dc.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteAdelicGaussians_OrderedCechToCatCochainsOneApplyValueAtSubset
import Theorems.hex_4d.hex_6e.Thm_GroundTheory_Automorphic_Reduction_adelicNorm_single_one
import Theorems.hex_81.hex_d3.Thm_GroundTheory_Automorphic_Reduction_adelicNorm_smul
import Theorems.hex_04.hex_82.Thm_GroundTheory_Automorphic_Reduction_hasFiniteContent_single_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open scoped NumberField.AdeleRing
open Ad3 Ad3.K Ad3.K.GA
variable {K : Type} [Field K] [NumberField K]
local notation "M3A" => Matrix (Fin 3) (Fin 3) 𝔸[K]
open Ad3.K.GA.majorantEstimates
local notation "𝔸f" => FiniteAdeleRing (𝓞 K) K
namespace Ad3.K.GA.majorantEstimates
theorem _root_.solution (i : Fin 3) (t : (𝔸[K])ˣ) :
    Reduction.adelicNorm ((t : 𝔸[K]) • (Pi.single i (1 : 𝔸[K]) : Fin 3 → 𝔸[K])) = IdeleGroup.ideleModule K t := by
  rw [Reduction.adelicNorm_smul (Reduction.hasFiniteContent_single_one i), Reduction.adelicNorm_single_one, mul_one]
end Ad3.K.GA.majorantEstimates
