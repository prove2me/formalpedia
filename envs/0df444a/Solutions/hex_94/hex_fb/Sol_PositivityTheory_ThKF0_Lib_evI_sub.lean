-- Prove2me | solution 1 for PositivityTheory.ThKF0.Lib.evI_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T12:15:34.072952+00:00
-- url     : https://prove2.me/submissions/dab24eae-ed52-449c-915d-3f98c21c996a

import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_0a.hex_20.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_FiniteAdeleTopology
import Definitions.hex_d0.hex_82.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsBoundPolyMulExpAlt
import Definitions.hex_1e.hex_be.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_NormIteratedFDerivIdLeOneAdd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Filter Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Matrix
open scoped TensorProduct SchwartzMap LineDeriv ComplexConjugate
open PositivityTheory PositivityTheory.ThKF0 PositivityTheory.ThKF0.Lib
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]
namespace PositivityTheory.ThKF0.Lib
theorem _root_.solution (a b : AF F) : evI F (a - b) = evI F a - evI F b :=
  map_sub (InfiniteAdeleRing.ringEquiv_mixedSpace F) a.1 b.1
end PositivityTheory.ThKF0.Lib
