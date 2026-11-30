-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__NZ_thetaFull_io_052321fee2d2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T18:28:36.927363+00:00
-- url     : https://prove2.me/submissions/0dd22f11-7b9a-471d-ac9c-167ea1268ed9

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
theorem _root_.solution : (thetaFull D).TieIo := fun μ j _ y x => by
  unfold ThetaX.petY ThetaX.dnY
  rw [thetaFull_mY, thetaFull_mY, one_mul, one_smul]
  show petH D (rowI D μ j (D.what₂.io μ j (rowP D μ (j + 1) (rowI D μ (j + 1) y)))) (rowI D μ j x) = _
  rw [component_inclusion, pet_rowI, component_inclusion]
end Formalism.BasicNotions.Examples₂.NZ
