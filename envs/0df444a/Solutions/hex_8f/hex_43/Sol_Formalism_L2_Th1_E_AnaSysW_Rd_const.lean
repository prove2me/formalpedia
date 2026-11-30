-- Prove2me | solution 1 for Formalism.L2.Th1.E.AnaSysW.Rd.const
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T19:23:06.291687+00:00
-- url     : https://prove2.me/submissions/317f8efd-4d11-4455-9d5c-9b837395e7df

import Definitions.hex_8f.hex_b6.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_StatementW
import Definitions.hex_11.hex_27.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_ShiftPtsInt
import Definitions.hex_07.hex_16.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_NonsingularJetNorms_AnaSysW
import Theorems.hex_e0.hex_2b.Thm_Formalism_L2_Th1_E_AnaSysW_inW_const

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
namespace Formalism.L2.Th1.E.AnaSysW
namespace Rd
theorem _root_.solution (c : ℂ) : Rd l ι W (fun _ => c) (C (ι c)) := by
  exact ⟨analyticAt_const, inW_const (l := l) (ι := ι) (W := W) c⟩
end Rd
end Formalism.L2.Th1.E.AnaSysW
