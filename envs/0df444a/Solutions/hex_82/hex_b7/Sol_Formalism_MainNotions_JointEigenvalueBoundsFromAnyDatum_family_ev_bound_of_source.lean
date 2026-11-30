-- Prove2me | solution 1 for Formalism.MainNotions.JointEigenvalueBoundsFromAnyDatum.family_ev_bound_of_source
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T21:14:05.438418+00:00
-- url     : https://prove2.me/submissions/07f6289f-aff8-46c3-8140-ce1cc6d13b96

import Definitions.hex_5c.hex_c2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ThinScalesBound
import Definitions.hex_cd.hex_60.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ChainLength
import Definitions.hex_d6.hex_3a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_JointEvBounds
import Theorems.hex_09.hex_c7.Thm_Formalism_MainNotions_JointEigenvalueBoundsFromAnyDatum_sizes_bound_of_log_estimates
import Theorems.hex_d2.hex_91.Thm_Formalism_MainNotions_JointEvBounds_ownEv_of_all

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions
variable {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps)
namespace Formalism.MainNotions
namespace JointEigenvalueBoundsFromAnyDatum
theorem _root_.solution (h : ThinScalesBound.OrbitValuationBound Fm) : JointEigenvalueBoundsFromAnyDatum.admF5 Fm :=
  let ⟨C, h⟩ := h; JointEvBounds.ownEv_of_all Fm fun x i => JointEigenvalueBoundsFromAnyDatum.sizes_bound_of_log_estimates _ C (h x i)
end JointEigenvalueBoundsFromAnyDatum
end Formalism.MainNotions
