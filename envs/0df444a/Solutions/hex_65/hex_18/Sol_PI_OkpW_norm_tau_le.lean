-- Prove2me | solution 1 for PI.OkpW.norm_tau_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T04:52:43.008695+00:00
-- url     : https://prove2.me/submissions/27aa9787-345f-4b0b-9604-f23faddc53f5

import Mathlib
import Definitions.hex_90.hex_c3.Def_Formalism_PeriodIntegrals_OkpInert
import Definitions.hex_a7.hex_72.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_InertPrimeTeichmuller_NormLeOneOfIntegralInt
import Theorems.hex_dd.hex_49.Thm_PI_OkpW_norm_le_one_of_integral_int

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
noncomputable section
open PI PI.OkpW
variable {p : ℕ} [hp : Fact p.Prime]
variable {K : Type} [Field K] [NumberField K]
namespace PI.OkpW
theorem _root_.solution (τ : K →+* ℂ_[p]) (a : 𝓞 K) : ‖τ (a : K)‖ ≤ 1 :=
by
  have hI : IsIntegral ℤ (τ (a : K)) := by
    obtain ⟨f, hm, he⟩ := RingOfIntegers.isIntegral_coe a
    refine ⟨f, hm, ?_⟩
    have := congrArg τ he
    rw [Polynomial.hom_eval₂, map_zero] at this
    rwa [Subsingleton.elim (τ.comp (algebraMap ℤ K)) (algebraMap ℤ ℂ_[p])] at this
  exact norm_le_one_of_integral_int _ hI
end PI.OkpW
