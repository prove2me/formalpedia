-- Prove2me | solution 1 for PI.OkpW.norm_tau_dvd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T05:18:17.583744+00:00
-- url     : https://prove2.me/submissions/a6b959e0-0bbf-4dd7-9154-900ac4cff874

import Mathlib
import Definitions.hex_90.hex_c3.Def_Formalism_PeriodIntegrals_OkpInert
import Definitions.hex_a7.hex_72.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_InertPrimeTeichmuller_NormLeOneOfIntegralInt
import Theorems.hex_80.hex_e8.Thm_PI_OkpW_norm_p_cp
import Theorems.hex_65.hex_18.Thm_PI_OkpW_norm_tau_le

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
theorem _root_.solution (τ : K →+* ℂ_[p]) {a : 𝓞 K} {k : ℕ} (h : (p : 𝓞 K) ^ k ∣ a) :
    ‖τ (a : K)‖ ≤ (p : ℝ)⁻¹ ^ k := by
  obtain ⟨b, rfl⟩ := h
  have : τ (((p : 𝓞 K) ^ k * b : 𝓞 K) : K) = (p : ℂ_[p]) ^ k * τ (b : K) := by simp
  rw [this, norm_mul, norm_pow, norm_p_cp]
  exact mul_le_of_le_one_right (by positivity) (norm_tau_le τ b)
end PI.OkpW
