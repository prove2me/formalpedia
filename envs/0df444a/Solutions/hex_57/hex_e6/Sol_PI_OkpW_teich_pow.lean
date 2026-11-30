-- Prove2me | solution 1 for PI.OkpW.teich_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T18:56:33.321417+00:00
-- url     : https://prove2.me/submissions/9c216c2f-523c-4134-870c-8c0a280f4b84

import Mathlib
import Definitions.hex_f5.hex_0b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_InertPrimeTeichmuller_CFrob
import Definitions.hex_37.hex_3a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_InertPrimeTeichmuller_DvdPowQSub
import Theorems.hex_09.hex_58.Thm_PI_OkpW_tau_pow
import Theorems.hex_e5.hex_67.Thm_PI_OkpW_teich_spec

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
namespace PI.OkpW
theorem _root_.solution (τ : K →+* ℂ_[p]) (hq : ∀ b : 𝓞 K, (p : 𝓞 K) ∣ b ^ (p ^ 2) - b) (a : 𝓞 K) :
    teich τ a ^ (p ^ 2) = teich τ a := by
  have h1 := ((teich_spec τ hq a).1).pow (p ^ 2)
  have h2 := (tendsto_add_atTop_iff_nat 1).mpr (teich_spec τ hq a).1
  have e : (fun k => tseq τ a k ^ (p ^ 2)) = fun k => tseq τ a (k + 1) := by
    funext k
    simp only [tseq]
    rw [← tau_pow, ← pow_mul, ← pow_succ]
  rw [e] at h1
  exact tendsto_nhds_unique h1 h2
end PI.OkpW
