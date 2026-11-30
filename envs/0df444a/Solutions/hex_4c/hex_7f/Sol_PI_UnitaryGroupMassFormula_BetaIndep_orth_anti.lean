-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.BetaIndep.orth_anti
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T07:16:36.635107+00:00
-- url     : https://prove2.me/submissions/e4ea617d-53a5-4dfe-8b9c-1df1dcb7f9d1

import Mathlib
import Definitions.hex_d8.hex_29.Def_Formalism_PeriodIntegrals_ScalPairs
import Definitions.hex_fd.hex_02.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_Lemmas
import Definitions.hex_79.hex_dd.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaIndependence_YliftLeOrth
import Theorems.hex_6a.hex_62.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_mem_orth


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.BetaIndep
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
namespace PI.UnitaryGroupMassFormula.BetaIndep
theorem _root_.solution {U W : Submodule E S.V} (h : U ≤ W) : orth S W ≤ orth S U := by
  intro v hv
  rw [PI.UnitaryGroupMassFormula.BetaLUniq.mem_orth] at hv ⊢
  exact fun x hx => hv x (h hx)
end PI.UnitaryGroupMassFormula.BetaIndep
