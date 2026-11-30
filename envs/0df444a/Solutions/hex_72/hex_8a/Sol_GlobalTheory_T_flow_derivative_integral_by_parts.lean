-- Prove2me | solution 1 for GlobalTheory.T.flow_derivative_integral_by_parts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T01:35:57.203777+00:00
-- url     : https://prove2.me/submissions/74efc61b-9072-41b0-83bf-5a8acbe84e41

import Mathlib
import Definitions.hex_98.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlowDerivativeIntegralByParts
import Mathlib
import Definitions.hex_97.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlowDerivativeIntegralByPartsStatement
import Theorems.hex_06.hex_83.Thm_GlobalTheory_eLpNorm_diffQuot_sub_deriv_le_iSup


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {H : Type} [inst : Group H] [inst_1 : TopologicalSpace H] [inst_2 : IsTopologicalGroup H] [inst_3 : LocallyCompactSpace H] [inst_4 : SecondCountableTopology H] [inst_5 : T2Space H] [inst_6 : MeasurableSpace H] [inst_7 : BorelSpace H] (μ : Measure H) [inst_8 : μ.IsHaarMeasure] (𝓕 : Set H) (γ : Multiplicative ℝ →* H), Continuous γ → ∀ (f f₁ : H → ℂ), (∀ x, HasDerivAt (fun t : ℝ => f (x * γ (Multiplicative.ofAdd t))) (f₁ x) 0) → Continuous f₁ → ∀ (t : ℝ), t ≠ 0 → eLpNorm (fun x => (t : ℂ)⁻¹ * (f (x * γ (Multiplicative.ofAdd t)) - f x) - f₁ x) 2 (μ.restrict 𝓕) ≤ ⨆ s ∈ Set.uIcc 0 t, eLpNorm (fun x => f₁ (x * γ (Multiplicative.ofAdd s)) - f₁ x) 2 (μ.restrict 𝓕) := by
  first | exact @GlobalTheory.eLpNorm_diffQuot_sub_deriv_le_iSup | exact GlobalTheory.eLpNorm_diffQuot_sub_deriv_le_iSup | (intros; apply GlobalTheory.eLpNorm_diffQuot_sub_deriv_le_iSup <;> assumption)
end _root_.GlobalTheory.T
