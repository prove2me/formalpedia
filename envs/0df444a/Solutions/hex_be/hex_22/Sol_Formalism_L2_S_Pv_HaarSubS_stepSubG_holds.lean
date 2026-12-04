-- Prove2me | solution 1 for Formalism.L2.S.Pv.HaarSubS.stepSubG_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T06:40:49.883513+00:00
-- url     : https://prove2.me/submissions/8f45a5fe-7a60-4982-8600-47508d6c3073

import Mathlib
import Definitions.hex_08.hex_12.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_HaarSubSF
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_6f.hex_63.Def_Formalism_LocalRingCardinality_IntCastDvdOfDvdIntegers
import Definitions.hex_fa.hex_95.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_NMeasInv
import Definitions.hex_ad.hex_b4.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_QuotNuSigma
import Definitions.hex_21.hex_8c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_HaarSubSWire
import Theorems.hex_13.hex_70.Thm_Formalism_L2_S_Pv_HaarSubS_measN_holds
import Theorems.hex_28.hex_6f.Thm_Formalism_L2_S_Pv_HaarSubS_nuQSFinite_holds
import Theorems.hex_76.hex_56.Thm_Formalism_L2_S_Pv_HaarSubS_stepSubG_of_MN


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting
open scoped InnerProductSpace TensorProduct Classical ENNReal
open Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism Formalism.L2 Formalism.L2.S Formalism.L2.S.Pv Formalism.L2.S.Pv.HaarSubS
namespace Formalism.L2.S.Pv.HaarSubS
theorem _root_.solution : Formalism.L2.SG.RealObj.EnergyInst.StepSubG := stepSubG_of_MN measN_holds nuQSFinite_holds
end Formalism.L2.S.Pv.HaarSubS
