-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.BetaLUniq.LR.z_mem_orth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T17:07:02.230906+00:00
-- url     : https://prove2.me/submissions/20817565-4b12-41eb-8956-98ac046c6586

import Mathlib
import Definitions.hex_33.hex_a8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_Skeleton
import Definitions.hex_fd.hex_02.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_Lemmas
import Definitions.hex_ad.hex_10.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_LineReduce
import Theorems.hex_1a.hex_95.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_LR_mem_orth_span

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
theorem _root_.solution {r : ℕ} {T : E} (F : LFlag S r T) : F.fl.z ∈ orth S (Xsp F) := by
  show F.fl.z ∈ orth S (Submodule.span E (Set.range F.fl.e))
  rw [mem_orth_span]
  rintro _ ⟨a, rfl⟩
  exact F.fl.z_orth a
end PI.UnitaryGroupMassFormula.BetaLUniq.LR
