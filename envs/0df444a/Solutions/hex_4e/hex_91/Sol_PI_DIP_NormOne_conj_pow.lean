-- Prove2me | solution 1 for PI.DIP.NormOne.conj_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T18:38:51.101628+00:00
-- url     : https://prove2.me/submissions/f614fb41-fdc5-43da-8af2-ccda4a66d3e0

import Mathlib
import Definitions.hex_d8.hex_62.Def_Formalism_PeriodIntegrals_DetIdPG
import Definitions.hex_4e.hex_75.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DeterminantIdentity_StNormOne
import Definitions.hex_6e.hex_b7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DeterminantIdentity_NormOne
import Theorems.hex_63.hex_6b.Thm_PI_DIP_NormOne_conj_mul
import Theorems.hex_ab.hex_f5.Thm_PI_DIP_NormOne_conj_one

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
theorem _root_.solution (c : E →+* E) (hc : ∀ x, c (c x) = x) {A B : Submodule (𝓞 E) E}
    (hB : ∀ x, x ∈ B ↔ c x ∈ A) : ∀ n : ℕ, ∀ x, x ∈ B ^ n ↔ c x ∈ A ^ n := by
  intro n
  induction n with
  | zero => simpa only [pow_zero] using conj_one c hc
  | succ n ih =>
    simp only [pow_succ]
    exact conj_mul c hc ih hB
end PI.DIP.NormOne
