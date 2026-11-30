-- Prove2me | solution 1 for Formalism.L2.Th1.A.ZSer.field_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-25T01:28:00.129666+00:00
-- url     : https://prove2.me/submissions/030c4e4a-8c27-4622-9eb5-1c66586fcbeb

import Definitions.hex_31.hex_7c.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_StatementG
import Definitions.hex_08.hex_fb.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_WeierstrassSubstitution_CompInv
import Definitions.hex_5f.hex_72.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_WeierstrassSubstitution_CurveSer
import Definitions.hex_e6.hex_90.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_WeierstrassSubstitution_FlowBasic
import Definitions.hex_ec.hex_9e.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_WeierstrassSubstitution_EqWSerSubst
import Definitions.hex_6c.hex_11.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_WeierstrassSubstitution_LogExp
import Definitions.hex_f4.hex_2f.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_WeierstrassSubstitution_FormalGroupEqWSeries
import Definitions.hex_35.hex_7b.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_WeierstrassSubstitution_SubstPairSubst
import Theorems.hex_0a.hex_80.Thm_Formalism_L2_Th1_A_ZSer_FF_cc
import Theorems.hex_ce.hex_48.Thm_Formalism_L2_Th1_A_ZSer_zSer_cc
import Theorems.hex_4d.hex_33.Thm_Formalism_L2_Th1_A_ZSer_log_inj
import Theorems.hex_b6.hex_e5.Thm_Formalism_L2_Th1_A_ZSer_log_FF
import Theorems.hex_e1.hex_91.Thm_Formalism_L2_Th1_A_ZSer_log_zSer
import Theorems.hex_08.hex_cd.Thm_Formalism_L2_Th1_A_IsDer_map_add


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries
universe u v
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.A
open Formalism.L2.Th1.A.ZSer
local notation "FF[" W "](" a ", " b ")" =>
  MvPowerSeries.subst (![a, b] : Fin 2 → PowerSeries _) (fgl W)
variable {K : Type u} [Field K] [CharZero K] (W : WeierstrassCurve K)
namespace Formalism.L2.Th1.A.ZSer
theorem _root_.solution (hL : FglLog.{u}) (m n : ℤ) :
    FF[W](zSer W m, zSer W n) = zSer W (m + n) := by
  apply log_inj W (FF_cc W (zSer_cc W m) (zSer_cc W n)) (zSer_cc W (m + n))
  rw [log_FF W hL (zSer_cc W m) (zSer_cc W n), log_zSer W hL m, log_zSer W hL n, log_zSer W hL (m + n),
    Int.cast_add, map_add, add_mul]
end Formalism.L2.Th1.A.ZSer
