-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__NZ_thG_pos_f477f3df9771
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T08:08:35.316157+00:00
-- url     : https://prove2.me/submissions/a73e8ab4-c5e3-4c57-9dbb-5d11c8563a03

import Definitions.hex_db.hex_69.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ThetaFullColIsom
import Definitions.hex_5e.hex_3c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleySignature
import Definitions.hex_15.hex_cd.Def_Formalism_SharpRestriction_Divisibility_InnerProductFormulaField
import Definitions.hex_15.hex_e6.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ThetaFamilyAdmissibleThree
import Theorems.hex_4f.hex_ad.Thm_P2M_Formalism_BasicNotions_Examples__NZ_ne_Zsp_5bb301a542bf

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
theorem _root_.solution {W : HSp D} (h : 0 < W.rank) (Φ F) : thG D W Φ F = Φ F := by
  unfold thG; rw [if_neg (ne_Zsp D h)]; rfl
end Formalism.BasicNotions.Examples₂.NZ
