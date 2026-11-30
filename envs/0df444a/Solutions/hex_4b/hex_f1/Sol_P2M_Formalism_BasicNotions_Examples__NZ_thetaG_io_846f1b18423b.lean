-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__NZ_thetaG_io_846f1b18423b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T08:18:00.512876+00:00
-- url     : https://prove2.me/submissions/2724ce54-c674-4a75-83e0-278fa3252846

import Definitions.hex_db.hex_69.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ThetaFullColIsom
import Definitions.hex_5e.hex_3c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleySignature
import Definitions.hex_15.hex_cd.Def_Formalism_SharpRestriction_Divisibility_InnerProductFormulaField
import Definitions.hex_15.hex_e6.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ThetaFamilyAdmissibleThree
import Theorems.hex_db.hex_d8.Thm_P2M_Formalism_BasicNotions_Examples__NZ_rowQ_rowJ_db9c7f0239cf
import Theorems.hex_41.hex_f1.Thm_P2M_Formalism_BasicNotions_Examples__NZ_inner_rowJ_092cae4ce6bc
import Theorems.hex_51.hex_b8.Thm_P2M_Formalism_BasicNotions_Examples__NZ_thG_pos_f477f3df9771
import Theorems.hex_02.hex_68.Thm_P2M_Formalism_BasicNotions_Examples__NZ_thetaG_mY_95df8ba4305a
import Theorems.hex_a8.hex_77.Thm_P2M_Formalism_BasicNotions_Examples__NZ_spY_pos_fc4ac1bbdf9e
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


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
theorem _root_.solution : (thetaG D).TieIo := fun μ j hj y x => by
  unfold ThetaX.petY ThetaX.dnY
  rw [thetaG_mY, thetaG_mY, one_mul, one_smul]
  show inner ℂ (thG D (D.sp.Y j) ((rowJ D μ j).comp ((D.what₂.io μ j).comp (rowQ D μ (j + 1))))
    (toTopG D (rowJ D μ (j + 1)) y)) (rowJ D μ j x) = _
  rw [thG_pos D (spY_pos D j hj.le)]
  show inner ℂ (rowJ D μ j (D.what₂.io μ j (rowQ D μ (j + 1) (rowJ D μ (j + 1) y)))) (rowJ D μ j x) = _
  rw [rowQ_rowJ, inner_rowJ, rowQ_rowJ]
end Formalism.BasicNotions.Examples₂.NZ
