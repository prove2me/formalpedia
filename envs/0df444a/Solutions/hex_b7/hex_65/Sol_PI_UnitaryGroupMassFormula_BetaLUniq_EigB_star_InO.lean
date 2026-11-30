-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.BetaLUniq.EigB.star_InO
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T17:07:06.310641+00:00
-- url     : https://prove2.me/submissions/320823c0-7f82-4682-89f0-fdc065789b89

import Mathlib
import Definitions.hex_49.hex_58.Def_Formalism_PeriodIntegrals_BetaLUniq
import Definitions.hex_fd.hex_02.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_Lemmas
import Definitions.hex_18.hex_98.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_EqZeroOfNormLtOne
import Definitions.hex_6f.hex_4f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_FlagVectorMemLocalization
import Theorems.hex_07.hex_ab.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_EigB_cO_coe

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat IsDedekindDomain
open PI.UnitaryGroupMassFormula.BetaLUniq.EigA
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.BetaLUniq PI.UnitaryGroupMassFormula.BetaLUniq.EigB
variable {E : Type} [Field E] [NumberField E] [StarRing E]
namespace PI.UnitaryGroupMassFormula.BetaLUniq.EigB
theorem _root_.solution {x : E} (h : InO x) : InO (star x) := by
  obtain ⟨o, rfl⟩ := h
  exact ⟨cO o, cO_coe o⟩
end PI.UnitaryGroupMassFormula.BetaLUniq.EigB
