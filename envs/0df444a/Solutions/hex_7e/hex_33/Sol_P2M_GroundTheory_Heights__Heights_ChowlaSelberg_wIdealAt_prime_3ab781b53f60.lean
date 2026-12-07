-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_ChowlaSelberg_wIdealAt_prime_3ab781b53f60
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:56:01.116893+00:00
-- url     : https://prove2.me/submissions/87fb0c83-2448-44d9-8517-fd65dd71c132

import Mathlib
import Definitions.hex_67.hex_77.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_Statements
import Definitions.hex_4c.hex_36.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PWIdealField
import Definitions.hex_51.hex_7a.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PWIdealPrimes
import Definitions.hex_37.hex_e4.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PWIdealPrincipal
import Definitions.hex_38.hex_01.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PWIdeal
import Theorems.hex_d4.hex_27.Thm_P2M_GroundTheory_Heights__Heights_ChowlaSelberg_wIdealAt_span_1440386488ed
import Theorems.hex_d3.hex_78.Thm_P2M_GroundTheory_Heights__Heights_ChowlaSelberg_wIdealAt_split_2088dd9771c3
import Theorems.hex_88.hex_99.Thm_P2M_GroundTheory_Heights__Heights_ChowlaSelberg_prime_cases_0cd15a1e610c


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.ChowlaSelberg
open NumberField GroundTheory.Global GroundTheory.Global.Elliptic
open scoped nonZeroDivisors
noncomputable section
variable {K : Type} [Field K] [NumberField K]
namespace GroundTheory.Heights₂.Heights.ChowlaSelberg
theorem _root_.solution [Algebra.IsQuadraticExtension ℚ K] {S : PrimeDiscriminant K}
    [IsTotallyComplex K] (hC : WCocycle.Statement S) (hU : WUnitOffPrime.Statement S)
    (σ : K →+* ℂ) (L : PeriodPair) (hL : latticeEnd L = cmRing σ) (𝔭 : (Ideal (𝓞 K))⁰)
    (h𝔭 : (𝔭 : Ideal (𝓞 K)).IsPrime) : WIdealAt σ L 𝔭 := by
  have h𝔭0 : (𝔭 : Ideal (𝓞 K)) ≠ ⊥ := by rw [← Ideal.zero_eq_bot]; exact nonZeroDivisors.coe_ne_zero 𝔭
  rcases prime_cases S.prime S.discr_eq (𝔭 : Ideal (𝓞 K)) h𝔭0 with ⟨a, ha⟩ | ⟨p, hp, hN𝔭, 𝔮, h𝔮, hN𝔮, hpq, hne⟩
  · have ha0 : a ≠ 0 := by
      rintro rfl
      rw [Ideal.span_singleton_eq_bot.2 rfl] at ha
      exact h𝔭0 ha
    have e : 𝔭 = spanNZ a ha0 := Subtype.ext ha
    rw [e]
    exact wIdealAt_span σ L hL a ha0
  · have h𝔮0 : 𝔮 ≠ 0 := by
      rintro rfl
      rw [Ideal.zero_eq_bot, Ideal.absNorm_bot] at hN𝔮
      exact hp.ne_zero hN𝔮.symm
    exact wIdealAt_split hC hU σ L hL p hp 𝔭 ⟨𝔮, mem_nonZeroDivisors_of_ne_zero h𝔮0⟩ h𝔭 h𝔮 hN𝔭
      hN𝔮 hpq hne
end GroundTheory.Heights₂.Heights.ChowlaSelberg
