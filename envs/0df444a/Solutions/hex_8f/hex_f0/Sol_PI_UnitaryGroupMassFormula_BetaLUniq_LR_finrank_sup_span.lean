-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.BetaLUniq.LR.finrank_sup_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T01:17:13.411318+00:00
-- url     : https://prove2.me/submissions/8a552063-22ed-42a6-bc75-cb4b2cf215ad

import Mathlib
import Definitions.hex_33.hex_a8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_Skeleton
import Definitions.hex_fd.hex_02.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_Lemmas
import Definitions.hex_ad.hex_10.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_LineReduce
import Theorems.hex_e9.hex_f4.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_LR_inf_span_eq_bot

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.BetaLUniq
open PI.UnitaryGroupMassFormula.BetaLUniq.LR
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E}
namespace PI.UnitaryGroupMassFormula.BetaLUniq.LR
theorem _root_.solution {P : Submodule E S.V} {v : S.V} (hv : v ∉ P) :
    finrank E (P ⊔ Submodule.span E {v} : Submodule E S.V) = finrank E P + 1 := by
  have hv0 : v ≠ 0 := fun h => hv (h ▸ P.zero_mem)
  have := Submodule.finrank_sup_add_finrank_inf_eq P (Submodule.span E {v})
  rw [inf_span_eq_bot hv, finrank_bot, finrank_span_singleton hv0] at this
  omega
end PI.UnitaryGroupMassFormula.BetaLUniq.LR
