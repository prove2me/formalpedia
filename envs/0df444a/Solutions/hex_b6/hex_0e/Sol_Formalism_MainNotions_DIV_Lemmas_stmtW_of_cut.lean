-- Prove2me | solution 1 for Formalism.MainNotions.DIV.Lemmas.stmtW_of_cut
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T16:05:52.248258+00:00
-- url     : https://prove2.me/submissions/08d64526-c12b-4d4c-98eb-7f3388e486fc

import Definitions.hex_7b.hex_29.Def_Formalism_PeriodIntegrals_NablaSpans_ExpansionCoeffValuationGe
import Definitions.hex_0b.hex_fd.Def_Formalism_PeriodIntegrals_NablaSpans_MinorProdSpanHasCompl
import Definitions.hex_fc.hex_ad.Def_Formalism_SharpRestriction_Divisibility_OrbitPlaces
import Definitions.hex_a2.hex_0c.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_MinorSpanCompl
import Definitions.hex_8a.hex_85.Def_Formalism_SharpRestriction_Divisibility_ChainOperators_WeightFramesOfSubgroupFrames
import Theorems.hex_d9.hex_e8.Thm_Formalism_MainNotions_DIV_Lemmas_weight_frames_of_generic_frames

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.Lemmas
namespace Formalism.MainNotions.DIV.Lemmas
theorem _root_.solution (h : CutKW.KW) (D : D7) : Formalism.MainNotions.OrbitPlaces.WeightsFromStandardBasis D := fun _ => weight_frames_of_generic_frames h D
end Formalism.MainNotions.DIV.Lemmas
