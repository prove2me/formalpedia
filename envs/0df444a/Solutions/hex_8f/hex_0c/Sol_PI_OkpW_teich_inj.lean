-- Prove2me | solution 1 for PI.OkpW.teich_inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:16:25.388592+00:00
-- url     : https://prove2.me/submissions/ea0a341e-ebb0-4319-9b02-46e889fe606e

import Mathlib
import Definitions.hex_37.hex_3a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_InertPrimeTeichmuller_DvdPowQSub
import Definitions.hex_10.hex_73.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_InertPrimeTeichmuller_TeichNeZero
import Theorems.hex_da.hex_54.Thm_PI_OkpW_dvd_of_close
import Theorems.hex_ab.hex_5e.Thm_PI_OkpW_pinv_lt_one
import Theorems.hex_5a.hex_48.Thm_PI_OkpW_teich_close


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Filter Topology
noncomputable section
open PI PI.OkpW
variable {K : Type} [Field K] [NumberField K] {p : ℕ} [hp : Fact p.Prime]
variable (hq : ∀ b : 𝓞 K, (p : 𝓞 K) ∣ b ^ (p ^ 2) - b)
include hq
namespace PI.OkpW
theorem _root_.solution (τ : K →+* ℂ_[p]) (hP : (Ideal.span {(p : 𝓞 K)}).IsPrime) {a b : 𝓞 K}
    (h : teich τ a = teich τ b) : (p : 𝓞 K) ∣ a - b := by
  apply dvd_of_close τ hP
  have ha := teich_close τ hq a
  have hb := teich_close τ hq b
  have e : τ (a : K) - τ (b : K) = (teich τ b - τ (b : K)) - (teich τ a - τ (a : K)) := by
    rw [h]; ring
  rw [e]
  calc _ ≤ max ‖teich τ b - τ (b : K)‖ ‖teich τ a - τ (a : K)‖ := by
        rw [sub_eq_add_neg _ (teich τ a - τ (a : K)), ← norm_neg (teich τ a - τ (a : K))]
        exact IsUltrametricDist.norm_add_le_max _ _
    _ ≤ (p : ℝ)⁻¹ := max_le hb ha
    _ < 1 := pinv_lt_one
end PI.OkpW
