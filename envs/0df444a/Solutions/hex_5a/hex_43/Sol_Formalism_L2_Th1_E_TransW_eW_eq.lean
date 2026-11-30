-- Prove2me | solution 1 for Formalism.L2.Th1.E.TransW.eW_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T19:19:59.37704+00:00
-- url     : https://prove2.me/submissions/cd1aee1c-c1f9-4faf-a4ba-f50d68e6c1b0

import Definitions.hex_8f.hex_b6.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_StatementW
import Definitions.hex_a5.hex_99.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_NonsingularJetNorms_VIntegral
import Definitions.hex_07.hex_16.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_NonsingularJetNorms_AnaSysW
import Definitions.hex_a6.hex_dc.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_NonsingularJetNorms_TransW
import Theorems.hex_8d.hex_90.Thm_Formalism_L2_Th1_E_TransW_gW_eq
import Theorems.hex_11.hex_ab.Thm_Formalism_L2_Th1_E_AnaSysW_fExp_cancel
import Theorems.hex_0c.hex_02.Thm_Formalism_L2_Th1_E_AnaSys_fExp_cancel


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
open Formalism.L2.Th1.F (opU sgStar th0 taylor0)
open Formalism.L2.Th1.B (fExp)
open Formalism.L2.Th1.E.TransW
variable (l : ℕ) [Fact l.Prime] (L : PeriodPair) (ι : ℂ ≃+* ℂ_[l]) (W : WeierstrassCurve ℂ_[l])
variable {l L ι W}
variable (l L ι W)
namespace Formalism.L2.Th1.E.TransW
theorem _root_.solution (t : ℂ) : eW l L ι W t = fExp (-(phW l L ι W)) * gW l L ι W t := by
  rw [gW_eq, ← mul_assoc, mul_comm (fExp (-(phW l L ι W))),
    AnaSysW.fExp_cancel (l := l) (L := L) (ι := ι) (W := W), one_mul]
end Formalism.L2.Th1.E.TransW
