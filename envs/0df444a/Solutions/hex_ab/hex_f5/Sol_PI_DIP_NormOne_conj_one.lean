-- Prove2me | solution 1 for PI.DIP.NormOne.conj_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T04:43:41.10077+00:00
-- url     : https://prove2.me/submissions/514d1867-8cf7-410f-a3fe-208c0708aa14

import Mathlib
import Definitions.hex_d8.hex_62.Def_Formalism_PeriodIntegrals_DetIdPG
import Definitions.hex_4e.hex_75.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DeterminantIdentity_StNormOne
import Definitions.hex_6e.hex_b7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DeterminantIdentity_NormOne
import Theorems.hex_f0.hex_cd.Thm_PI_DIP_NormOne_map_mem_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField nonZeroDivisors
open PI PI.DIP PI.DIP.NormOne
variable {E : Type} [Field E] [NumberField E]
namespace PI.DIP.NormOne
theorem _root_.solution (c : E →+* E) (hc : ∀ x, c (c x) = x) :
    ∀ x, x ∈ (1 : Submodule (𝓞 E) E) ↔ c x ∈ (1 : Submodule (𝓞 E) E) := by
  intro x
  refine ⟨map_mem_one c x, fun hx => ?_⟩
  have := map_mem_one c (c x) hx
  rwa [hc] at this
end PI.DIP.NormOne
