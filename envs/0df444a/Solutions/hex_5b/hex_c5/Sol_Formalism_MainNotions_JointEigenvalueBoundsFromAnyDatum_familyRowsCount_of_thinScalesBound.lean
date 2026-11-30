-- Prove2me | solution 1 for Formalism.MainNotions.JointEigenvalueBoundsFromAnyDatum.familyRowsCount_of_thinScalesBound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T21:25:39.457721+00:00
-- url     : https://prove2.me/submissions/1368008a-a505-4bdc-90f5-2ccc4871d421

import Definitions.hex_5c.hex_c2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ThinScalesBound
import Definitions.hex_cd.hex_60.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ChainLength
import Definitions.hex_d6.hex_3a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_JointEvBounds
import Theorems.hex_15.hex_6a.Thm_Formalism_MainNotions_JointEigenvalueBoundsFromAnyDatum_lifting_bounds_of_theorem_c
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
theorem _root_.solution (h : ThinScalesBound.OrbitValuationBound Fm) : JointEigenvalueBoundsFromAnyDatum.FamilyRowsCountHypothesis Fm :=
  let ⟨C, h⟩ := h; JointEvBounds.ownEv_of_all Fm fun x i => JointEigenvalueBoundsFromAnyDatum.lifting_bounds_of_theorem_c _ C (h x i)
end JointEigenvalueBoundsFromAnyDatum
end Formalism.MainNotions
