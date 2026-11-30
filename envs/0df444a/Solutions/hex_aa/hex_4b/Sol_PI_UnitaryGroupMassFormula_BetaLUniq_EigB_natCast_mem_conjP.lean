-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.BetaLUniq.EigB.natCast_mem_conjP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T03:31:48.239735+00:00
-- url     : https://prove2.me/submissions/61066d95-29c1-46bb-b4fd-9e6cb3b255e3

import Mathlib
import Definitions.hex_49.hex_58.Def_Formalism_PeriodIntegrals_BetaLUniq
import Definitions.hex_fd.hex_02.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_Lemmas
import Definitions.hex_18.hex_98.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_EqZeroOfNormLtOne
import Definitions.hex_6f.hex_4f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_FlagVectorMemLocalization
import Theorems.hex_8d.hex_45.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_EigB_mem_conjP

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
theorem _root_.solution (P : HeightOneSpectrum (𝓞 E)) (g : ℕ) (hg : (g : 𝓞 E) ∈ P.asIdeal) :
    (g : 𝓞 E) ∈ (conjPrime₂ P).asIdeal := by
  rw [mem_conjP, map_natCast]; exact hg
end PI.UnitaryGroupMassFormula.BetaLUniq.EigB
