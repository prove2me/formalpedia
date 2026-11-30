-- Prove2me | solution 1 for Formalism.L2.Th1.E.AnaSysW.hasDeriv_yf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T19:48:41.09369+00:00
-- url     : https://prove2.me/submissions/9a3a9157-bc06-4ee0-865f-82ee6e25841e

import Definitions.hex_8f.hex_b6.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_StatementW
import Definitions.hex_11.hex_27.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_ShiftPtsInt
import Definitions.hex_07.hex_16.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_NonsingularJetNorms_AnaSysW
import Theorems.hex_c3.hex_db.Thm_Formalism_L2_Th1_E_AnaSysW_Rd_add
import Theorems.hex_80.hex_2a.Thm_Formalism_L2_Th1_E_AnaSysW_hasDeriv_xf
import Theorems.hex_48.hex_f9.Thm_Formalism_ELL_FormalGroupPointsParam_Ev_add
import Theorems.hex_0c.hex_c1.Thm_Formalism_FG_InjVAux_HasOrd_add
import Theorems.hex_e6.hex_18.Thm_Formalism_FG_InvIntVAux_Low_add
import Theorems.hex_aa.hex_cf.Thm_Formalism_L2_Th1_A_Q1_first
import Theorems.hex_b6.hex_48.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_add
import Theorems.hex_28.hex_3b.Thm_Formalism_L2_Th1_E_AnaSys_Rd_add
import Theorems.hex_f2.hex_51.Thm_Formalism_L2_Th1_F_TaylorWp_T_add
import Theorems.hex_d9.hex_86.Thm_Formalism_L2_Th1_F_pSecond
import Theorems.hex_68.hex_8a.Thm_Formalism_LT_InvIntP_Low_add


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.E
open Formalism.L2.Th1.E.AnaSysW
open Formalism.L2.Th1
variable (l : ℕ) [Fact l.Prime] (L : PeriodPair) (ι : ℂ ≃+* ℂ_[l]) (W : WeierstrassCurve ℂ_[l])
variable {l ι W}
variable (l ι W)
variable {l L ι W}
variable (l L ι W)
variable {l L ι W}
variable (l L ι W)
variable {l L ι W}
open F.TaylorWp
variable (L : PeriodPair) (V : WeierstrassCurve ℂ) (t : ℂ)
namespace Formalism.L2.Th1.E.AnaSysW
theorem _root_.solution (z : ℂ) (hz : z + t ∉ L.lattice) :
    HasDerivAt (yf L V t) ((1 / 2) * ((6 * L.weierstrassP (z + t) ^ 2 - L.g₂ / 2) +
      -V.a₁ * L.derivWeierstrassP (z + t))) z := by
  have h2 : HasDerivAt (fun w => L.derivWeierstrassP (w + t)) (6 * L.weierstrassP (z + t) ^ 2 - L.g₂ / 2) z := by
    first
    | exact (F.pSecond L (z + t) hz).comp_add_const z t
    | exact HasDerivAt.comp_add_const z t (F.pSecond L (z + t) hz)
  have hx := hasDeriv_xf L V t z hz
  exact (h2.add ((hx.const_mul (-V.a₁)).add_const (-V.a₃))).const_mul (1 / 2)
end Formalism.L2.Th1.E.AnaSysW
