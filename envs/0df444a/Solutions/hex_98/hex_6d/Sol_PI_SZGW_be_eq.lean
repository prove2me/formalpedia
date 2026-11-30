-- Prove2me | solution 1 for PI.SZGW.be_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:27:43.754963+00:00
-- url     : https://prove2.me/submissions/60b72770-b4ef-4caa-8184-daee0b866f5e

import Definitions.hex_4b.hex_5b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SplitZeroClosedness_ZcFacts
import Definitions.hex_23.hex_fa.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SplitZeroClosedness_SplitZeroGBd
import Theorems.hex_27.hex_f2.Thm_PI_SZGW_add_eq
import Theorems.hex_0e.hex_dc.Thm_PI_SZGW_phAt_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
open PI PI.SZGW
open PI.BeDiagZp PI.BeDiagZp.Asm PI.BeDiagZp.ContPf
variable {p : ℕ} [Fact p.Prime] {σ : Type} (l ex ph : PowerSeries ℂ_[p])
namespace PI.SZGW
theorem _root_.solution (a b : MvPowerSeries σ ℂ_[p]) : PI.SplitZeroG.be l ex ph a b = be l ex ph a b := by
  simp only [PI.SplitZeroG.be, be, add_eq, phAt_eq]
end PI.SZGW
