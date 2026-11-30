-- Prove2me | solution 1 for GlobalTheory.T.positive_rank_one_proportional
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T07:18:04.440629+00:00
-- url     : https://prove2.me/submissions/5333e274-da11-461a-a074-cee083076c0e

import Mathlib
import Definitions.hex_81.hex_32.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_PositiveRankOneProportional
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_15.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_PositiveRankOneProportionalStatement
import Theorems.hex_91.hex_c8.Thm_GlobalTheory_hermitian_rankOne_kernel_shape


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (T W : Type) [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W] (l₀ La : T → W), (∀ v w, ContinuousLinearMap.adjoint ((innerSL ℂ (La v)).smulRight (l₀ w)) = (innerSL ℂ (La w)).smulRight (l₀ v)) → (∀ v ξ, (⟪ξ, ((innerSL ℂ (La v)).smulRight (l₀ v)) ξ⟫_ℂ).im = 0 ∧ 0 ≤ (⟪ξ, ((innerSL ℂ (La v)).smulRight (l₀ v)) ξ⟫_ℂ).re) → (∃ v, l₀ v ≠ 0) → ∃ c : ℝ, 0 ≤ c ∧ ∀ v, La v = (c : ℂ) • l₀ v := by
  first | exact @GlobalTheory.hermitian_rankOne_kernel_shape | exact GlobalTheory.hermitian_rankOne_kernel_shape | (intros; apply GlobalTheory.hermitian_rankOne_kernel_shape <;> assumption)
end _root_.GlobalTheory.T
