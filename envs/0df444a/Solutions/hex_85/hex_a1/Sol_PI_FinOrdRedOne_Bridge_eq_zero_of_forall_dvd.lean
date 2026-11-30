-- Prove2me | solution 1 for PI.FinOrdRedOne.Bridge.eq_zero_of_forall_dvd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T19:22:07.12012+00:00
-- url     : https://prove2.me/submissions/c1eaf447-6eb1-44da-8c5e-6a44ec0cc243

import Definitions.hex_18.hex_ad.Def_Formalism_PeriodIntegrals_FinOrdRedOne
import Definitions.hex_6e.hex_34.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FiniteOrderReduction_EqOneOfIsOfFinOrder
import Definitions.hex_14.hex_78.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FiniteOrderReduction_Bridge
import Theorems.hex_22.hex_03.Thm_PI_FinOrdRedOne_Bridge_maximalIdeal_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.FinOrdRedOne PI.FinOrdRedOne.Bridge
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Ideal WithZero
variable {E : Type} [Field E] [NumberField E]
namespace PI.FinOrdRedOne.Bridge
theorem _root_.solution (p : ℕ) (hp : p.Prime) (hU : Unram E p)
    (P : HeightOneSpectrum (𝓞 E)) (hpP : (p : 𝓞 E) ∈ P.asIdeal) (x : OP E P)
    (hx : ∀ k : ℕ, ((p : ℕ) : OP E P) ^ k ∣ x) : x = 0 := by
  have hne : IsLocalRing.maximalIdeal (OP E P) ≠ ⊤ := (IsLocalRing.maximalIdeal.isMaximal _).ne_top
  have hK := Ideal.iInf_pow_eq_bot_of_isLocalRing (IsLocalRing.maximalIdeal (OP E P)) hne
  rw [← Ideal.mem_bot, ← hK, Ideal.mem_iInf]
  intro k
  rw [maximalIdeal_eq p hp hU P hpP, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  exact hx k
end PI.FinOrdRedOne.Bridge
