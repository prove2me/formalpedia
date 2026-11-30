-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.TRGap.compactLoweringSpan_diag_stable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T00:53:36.861741+00:00
-- url     : https://prove2.me/submissions/43698f5c-9fdf-46cc-a493-2e1a5996dd18

import Definitions.hex_39.hex_ee.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_CFCoreA
import Definitions.hex_9a.hex_02.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_Unique
import Definitions.hex_3e.hex_7a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_CompactLoweringSpanDiagStable
import Theorems.hex_32.hex_b4.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_lowerWord_weight
import Theorems.hex_a7.hex_98.Thm_ReciprocityTheory_ChartRestriction_DS_lowWord_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.TRGap
variable {n : ℕ} {ε : Fin n → Bool}
variable {M : Type*} [AddCommGroup M] [Module ℂ M] {E : Fin n → Fin n → Module.End ℂ M}
namespace ReciprocityTheory.ChartRestriction.DS.TRGap
theorem _root_.solution (hE : Formalism.REAL.KRel ε E) {μ : Fin n → ℝ} {y : M}
    (hy : ∀ a, E a a y = (μ a : ℂ) • y) (a : Fin n) :
    ∀ x ∈ kLowSpan ε E y, E a a x ∈ kLowSpan ε E y := by
  have : kLowSpan ε E y ≤ (kLowSpan ε E y).comap (E a a) := by
    refine Submodule.span_le.2 ?_
    rintro x ⟨l, hl, rfl⟩
    show E a a (lowWord E y l) ∈ kLowSpan ε E y
    rw [lowerWord_weight hE hy l hl a]
    exact Submodule.smul_mem _ _ (lowWord_mem hl)
  exact fun x hx => this hx
end ReciprocityTheory.ChartRestriction.DS.TRGap
