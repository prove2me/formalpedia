-- Prove2me | solution 1 for Formalism.MainNotions.JointEigenvalueBoundsFromAnyDatum.theta_condition_family_of_linked
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T21:14:11.670103+00:00
-- url     : https://prove2.me/submissions/46f69316-a4b1-4d76-b126-aa219670c303

import Definitions.hex_5c.hex_c2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ThinScalesBound
import Definitions.hex_cd.hex_60.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ChainLength
import Definitions.hex_d6.hex_3a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_JointEvBounds
import Theorems.hex_13.hex_36.Thm_Formalism_MainNotions_JointEigenvalueBoundsFromAnyDatum_second_hypothesis_of_lifting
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
theorem _root_.solution (h : ThinScalesBound.OrbitValuationBound Fm) : JointEigenvalueBoundsFromAnyDatum.admF2 Fm :=
  let ⟨C, h⟩ := h; JointEvBounds.ownEv_of_all Fm fun x i => JointEigenvalueBoundsFromAnyDatum.second_hypothesis_of_lifting _ C (h x i)
end JointEigenvalueBoundsFromAnyDatum
end Formalism.MainNotions
