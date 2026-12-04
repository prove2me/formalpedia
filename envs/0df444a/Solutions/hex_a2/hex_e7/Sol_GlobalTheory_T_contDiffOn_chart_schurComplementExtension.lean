-- Prove2me | solution 1 for GlobalTheory.T.contDiffOn_chart_schurComplementExtension
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T10:31:34.811625+00:00
-- url     : https://prove2.me/submissions/ae71928d-d8d5-47b5-9838-5190113d1027

import Mathlib
import Definitions.hex_bc.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContDiffOnChartSchurComplementExtension
import Mathlib
import Definitions.hex_b9.hex_41.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsIdempotentElemIdemSf
import Definitions.hex_3c.hex_06.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContDiffOnChartSchurComplementExtensionStatement
import Theorems.hex_c1.hex_29.Thm_GlobalTheory_SchurExt_contDiffOn_chart_schurF


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CuspRep GlobalTheory.SchurExt
open scoped ContDiff Topology
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (m r : ℕ) (β : GA E (m + 1) → ℂ) (b₁ : GA E (r + 1) → ℂ) (χ : (Fin (r + 1) → Fin (m + 1) → Cinf E) → ℝ), (∀ g, ContDiffOn ℝ ∞ (chart β g) (invSet E (m + 1))) → (∀ g, ContDiffOn ℝ ∞ (chart b₁ g) (invSet E (r + 1))) → (∃ C : Set (GA E (r + 1)), IsCompact C ∧ ∀ p, b₁ p ≠ 0 → ∃ u ∈ GlobalTheory.JSW.NA E (r + 1), u⁻¹ * p ∈ C) → ContDiff ℝ ∞ χ → ∀ g, ContDiffOn ℝ ∞ (chart (schurF β b₁ χ) g) (invSet E (m + r + 1 + 1)) := by
  first | (exact @GlobalTheory.SchurExt.contDiffOn_chart_schurF) | (exact GlobalTheory.SchurExt.contDiffOn_chart_schurF) | (intros; apply GlobalTheory.SchurExt.contDiffOn_chart_schurF  <;> assumption)
end _root_.GlobalTheory.T
