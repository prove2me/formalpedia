-- Prove2me | solution 1 for GlobalTheory.T.lattice_count_integrable_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T01:41:16.135688+00:00
-- url     : https://prove2.me/submissions/90126c3f-b75c-4350-b096-636f754a677f

import Mathlib
import Definitions.hex_66.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeCountIntegrableBound
import Mathlib
import Definitions.hex_5a.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeCountIntegrableBoundStatement
import Theorems.hex_e6.hex_48.Thm_GlobalTheory_lintegral_ne_top_of_le_rpow_mul_translate


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped NNReal ENNReal
open MeasureTheory
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (G : Type) [Group G] [MeasurableSpace G] [MeasurableMul G] (μ : Measure G) [μ.IsMulLeftInvariant] (φ h : G → ℝ≥0∞), Measurable φ →
    ∫⁻ g, φ g ∂μ ≠ ⊤ → ∀ (T : ℕ → Finset G) (c : ℕ) (t : ℝ), (∀ m, 0 < m → (T m).card ≤ m ^ c) → (c : ℝ) + 1 < t →
    (∀ g, ∃ m, 0 < m ∧ ∃ x ∈ T m, h g ≤ (m : ℝ≥0∞) ^ (-t) * φ (x⁻¹ * g)) → ∫⁻ g, h g ∂μ ≠ ⊤ := by
  first | exact @GlobalTheory.lintegral_ne_top_of_le_rpow_mul_translate | exact GlobalTheory.lintegral_ne_top_of_le_rpow_mul_translate | (intros; apply GlobalTheory.lintegral_ne_top_of_le_rpow_mul_translate <;> assumption)
end _root_.GlobalTheory.T
