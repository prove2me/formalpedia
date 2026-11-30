-- Prove2me | solution 1 for PI.SRW.star_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T14:02:31.109735+00:00
-- url     : https://prove2.me/submissions/f42e9965-1ef9-40b5-bc44-629fff9182e6

import Mathlib
import Definitions.hex_e0.hex_fd.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SesquilinearRowSplitting_CoreStep
import Definitions.hex_bf.hex_53.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CMTraceSurjective_IsTrMulConjOfMem
import Definitions.hex_1b.hex_ca.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SesquilinearRowSplitting_AdjointActionReduction
import Theorems.hex_34.hex_db.Thm_PI_CMT_coe_conj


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
theorem _root_.solution (o : 𝓞 E) : ∃ o' : 𝓞 E, (o' : E) = star (o : E) :=
  ⟨PI.CMT.conj o, PI.CMT.coe_conj o⟩
end PI.SRW
