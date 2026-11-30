-- Prove2me | solution 1 for PI.SRW.cstab_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T15:30:51.176404+00:00
-- url     : https://prove2.me/submissions/2f474e69-0672-4dc4-9585-ed9d7e91933f

import Mathlib
import Definitions.hex_e0.hex_fd.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SesquilinearRowSplitting_CoreStep
import Definitions.hex_bf.hex_53.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CMTraceSurjective_IsTrMulConjOfMem
import Definitions.hex_1b.hex_ca.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SesquilinearRowSplitting_AdjointActionReduction
import Theorems.hex_60.hex_b1.Thm_PI_SRW_star_int

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions.S
open PI PI.SRW
variable {E : Type} [Field E] [NumberField E] [StarRing E]
namespace PI.SRW
theorem _root_.solution : CStab (1 : FractionalIdeal (nonZeroDivisors (𝓞 E)) E) := by
  intro x hx
  obtain ⟨o, rfl⟩ := (FractionalIdeal.mem_one_iff _).mp hx
  obtain ⟨o', ho'⟩ := star_int o
  exact (FractionalIdeal.mem_one_iff _).mpr ⟨o', ho'⟩
end PI.SRW
