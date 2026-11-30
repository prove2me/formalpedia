-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__NZ_spY_pos_fc4ac1bbdf9e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T07:58:51.563535+00:00
-- url     : https://prove2.me/submissions/1dc549c1-6106-48ef-b950-8de9aacb2619

import Definitions.hex_db.hex_69.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ThetaFullColIsom
import Definitions.hex_5e.hex_3c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleySignature
import Definitions.hex_15.hex_cd.Def_Formalism_SharpRestriction_Divisibility_InnerProductFormulaField
import Definitions.hex_15.hex_e6.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ThetaFamilyAdmissibleThree
import Theorems.hex_17.hex_c3.Thm_P2M_Formalism_BasicNotions_Examples__NZ_rankY_pos_aba38cdd2668

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.NZ
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.Inhab NumberField
attribute [local instance] Formalism.BasicNotions.Host.cmStar
attribute [local instance] Classical.propDecidable
variable (D : D7)
namespace Formalism.BasicNotions.Examples₂.NZ
theorem _root_.solution (j : ℕ) (hj : j ≤ D.R.m) : 0 < (D.sp.Y j).rank := by
  have := rankY_pos D D.R.t j hj
  rwa [tow_rec] at this
end Formalism.BasicNotions.Examples₂.NZ
