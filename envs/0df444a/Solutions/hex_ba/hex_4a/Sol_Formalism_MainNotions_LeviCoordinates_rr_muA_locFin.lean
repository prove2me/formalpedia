-- Prove2me | solution 1 for Formalism.MainNotions.LeviCoordinates.rr_muA_locFin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T21:18:25.364339+00:00
-- url     : https://prove2.me/submissions/5ccbb4ba-88dd-4b5c-8b2f-a470257ff10c

import Definitions.hex_44.hex_24.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_KernelConditionsIffWithoutRegularRep
import Definitions.hex_c7.hex_85.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CovolumeIndependentOfFundamentalDomain

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LeviCoordinates
open MeasureTheory NumberField Set Topology
open scoped InnerProductSpace ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData Formalism.MainNotions.BridgeLemma
namespace Formalism.MainNotions.LeviCoordinates
theorem _root_.solution (X : CData) (h : LocFinF X) : IsLocallyFiniteMeasure (X.I.muA X.μf) := by
  have : IsLocallyFiniteMeasure X.μf := h
  unfold AutInst.muA; infer_instance
end Formalism.MainNotions.LeviCoordinates
