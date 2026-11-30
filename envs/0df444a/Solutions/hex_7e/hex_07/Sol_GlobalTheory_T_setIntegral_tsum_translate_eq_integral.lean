-- Prove2me | solution 1 for GlobalTheory.T.setIntegral_tsum_translate_eq_integral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T05:05:57.858605+00:00
-- url     : https://prove2.me/submissions/db52744b-f6a8-4ac4-99a2-19ceb8255ba2

import Mathlib
import Definitions.hex_bd.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntegralUnfoldFundamentalDomain
import Definitions.hex_08.hex_75.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsPosHermFormV
import Definitions.hex_8c.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IntMIffInt
import Definitions.hex_17.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntegralUnfoldFundamentalDomainStatement
import Theorems.hex_77.hex_7e.Thm_GlobalTheory_integral_unfold_fundamentalDomain


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Complex MeasureTheory GlobalTheory.UnitaryTheta
open scoped BigOperators ComplexConjugate Real Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (V : Type) [NormedAddCommGroup V] [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V] (μ : Measure V) [μ.IsAddLeftInvariant] (Λ : AddSubgroup V) [Countable Λ] (Fd : Set V), IsAddFundamentalDomain Λ Fd μ → ∀ g : V → ℂ, Integrable g μ → IntegrableOn (fun z => ∑' y : Λ, g (z + y)) Fd μ ∧ ∫ z in Fd, ∑' y : Λ, g (z + y) ∂μ = ∫ z, g z ∂μ := by
  first | exact @GlobalTheory.integral_unfold_fundamentalDomain | exact GlobalTheory.integral_unfold_fundamentalDomain | (intros; apply GlobalTheory.integral_unfold_fundamentalDomain <;> assumption)
end _root_.GlobalTheory.T
