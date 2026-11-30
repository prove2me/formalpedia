-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Equi.measurable_infToMixed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-24T12:31:36.078162+00:00
-- url     : https://prove2.me/submissions/8f424020-0ec3-49d5-851c-775a6ec31a25

import Mathlib
import Definitions.hex_0a.hex_c5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CosetOff
import Definitions.hex_9b.hex_c0.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_InfiniteAdeleHaarMapEqScaledVolume
import Definitions.hex_68.hex_80.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArchimedeanFundamentalDomainIntegers
import Theorems.hex_c0.hex_52.Thm_GlobalTheory_CompanionTheory_SW_RealCoord_coord_measurable
import Theorems.hex_0f.hex_8b.Thm_GlobalTheory_CompanionTheory_SW_RealCoord_measurePreserving_toMixed


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology Filter GlobalTheory.CompanionTheory.Equi
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Equi
open GlobalTheory.CompanionTheory.SW.RealCoord
variable (F : Type) [Field F] [NumberField F] [IsTotallyReal F]
namespace GlobalTheory.CompanionTheory.Equi
theorem _root_.solution : Measurable (infToMixed F) := (measurePreserving_toMixed F).measurable.comp (coord_measurable F)
end GlobalTheory.CompanionTheory.Equi
