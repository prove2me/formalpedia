-- Prove2me | solution 1 for Formalism.L2.Th1.E.weierstrass_series_eq_transported
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T12:23:11.766803+00:00
-- url     : https://prove2.me/submissions/ccf0cba6-41a8-4922-9aaa-0668029f46ae

import Definitions.hex_8f.hex_b6.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_StatementW
import Definitions.hex_11.hex_27.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_ShiftPtsInt
import Definitions.hex_07.hex_16.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_NonsingularJetNorms_AnaSysW
import Theorems.hex_59.hex_db.Thm_Formalism_L2_Th1_E_AnaSysW_wpBridge
import Theorems.hex_da.hex_14.Thm_Formalism_L2_Th1_E_AnaSys_wpBridge
import Theorems.hex_a1.hex_dc.Thm_Formalism_L2_Th1_E_wpBridge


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
namespace Formalism.L2.Th1.E
theorem _root_.solution (l : ℕ) [Fact l.Prime] (L : PeriodPair) (ι : ℂ ≃+* ℂ_[l])
    (W : WeierstrassCurve ℂ_[l]) (hU : Unif l L ι W) :
    Formalism.L2.Th1.A.wpReg W = PowerSeries.map (ι : ℂ →+* ℂ_[l]) (Formalism.L2.Th1.F.pSeries L) := by
  exact AnaSysW.wpBridge hU
end Formalism.L2.Th1.E
