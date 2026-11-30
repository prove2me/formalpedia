-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__NZ_thetaFull_row_56d53ecc3be3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T17:03:44.000066+00:00
-- url     : https://prove2.me/submissions/a8e76a49-b7cd-4113-96ce-5673074eb131

import Definitions.hex_7a.hex_a1.Def_Formalism_SharpRestriction_InertJacobiLevels_ExtraTheta
import Definitions.hex_db.hex_69.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ThetaFullColIsom
import Theorems.hex_39.hex_81.Thm_P2M_Formalism_BasicNotions_Examples__NZ_component_inclusion_b393a49cc74e
import Theorems.hex_7e.hex_04.Thm_P2M_Formalism_BasicNotions_Examples__NZ_pet_rowI_4203c36575d9
import Theorems.hex_d6.hex_8d.Thm_P2M_Formalism_BasicNotions_Examples__NZ_thetaFull_mY_700c37d6d28e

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
theorem _root_.solution : (thetaFull D).TieRowIsom := fun μ j _ x y => by
  unfold ThetaX.petY
  rw [thetaFull_mY, one_mul]
  exact (pet_rowI D μ j x (rowI D μ j y)).trans (by rw [component_inclusion])
end Formalism.BasicNotions.Examples₂.NZ
