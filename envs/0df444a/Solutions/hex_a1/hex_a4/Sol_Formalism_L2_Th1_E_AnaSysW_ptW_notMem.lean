-- Prove2me | solution 1 for Formalism.L2.Th1.E.AnaSysW.ptW_notMem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T11:21:09.720435+00:00
-- url     : https://prove2.me/submissions/61d03f75-9d62-4529-9408-d796a99cc520

import Definitions.hex_8f.hex_b6.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_StatementW
import Definitions.hex_11.hex_27.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_ShiftPtsInt
import Definitions.hex_07.hex_16.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_NonsingularJetNorms_AnaSysW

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
namespace Formalism.L2.Th1.E.AnaSysW
theorem _root_.solution (hU : Unif l L ι W) (t : ℂ) (ht : t ∉ L.lattice) :
    ptW l L ι W t = .some _ _ (nonsing hU t ht) := by
  unfold ptW
  exact dif_pos ⟨ht, nonsing hU t ht⟩
end Formalism.L2.Th1.E.AnaSysW
