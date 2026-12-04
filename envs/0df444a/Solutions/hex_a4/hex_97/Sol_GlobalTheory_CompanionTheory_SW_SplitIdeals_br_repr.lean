-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SW.SplitIdeals.br_repr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T16:22:40.139612+00:00
-- url     : https://prove2.me/submissions/1bb12d5c-b8c8-4cf7-9696-2e60bc3f815c

import Mathlib
import Definitions.hex_40.hex_cb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsContent
import Definitions.hex_1b.hex_1a.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_TensorIntegerRingAlmostAllPlaces
import Definitions.hex_70.hex_8a.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_LocalRankOneDensityUniformizerPower
import Definitions.hex_f5.hex_36.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsSquareMulOfNonsquareUnits
import Definitions.hex_3f.hex_95.Def_GroundTheory_GlobalFields_LocalFieldAtPlace
import Definitions.hex_1e.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuadraticBasisIntegralOrder
import Theorems.hex_cb.hex_be.Thm_GlobalTheory_CompanionTheory_SW_GoodRing_coord_two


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
open GlobalTheory.CompanionTheory.WeilSiegel.Frame GlobalTheory.CompanionTheory.WeilSiegel.Free GlobalTheory.CompanionTheory.WeilSiegel.HypStep GlobalTheory.CompanionTheory.WeilSiegel.HypMass
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.SplitIdeals
variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
namespace GlobalTheory.CompanionTheory.SW.SplitIdeals
theorem _root_.solution (B : Module.Basis (Fin 2) K A) (hB0 : B 0 = 1) (e a b : K) :
    B.repr (br (B 1) e a b) 0 = (a + b) / 2 ∧ B.repr (br (B 1) e a b) 1 = (a - b) / (2 * e) :=
  GlobalTheory.CompanionTheory.SW.GoodRing.coord_two B hB0 _ _
end GlobalTheory.CompanionTheory.SW.SplitIdeals
