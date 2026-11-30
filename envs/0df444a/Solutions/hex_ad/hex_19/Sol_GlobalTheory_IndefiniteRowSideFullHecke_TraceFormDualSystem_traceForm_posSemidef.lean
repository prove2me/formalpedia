-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.TraceFormDualSystem.traceForm_posSemidef
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T01:08:06.970449+00:00
-- url     : https://prove2.me/submissions/436382c4-42f2-4a8e-8365-5d7bcecaf4cc

import Mathlib
import Definitions.hex_38.hex_df.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_TraceFormDualSystem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.TraceFormDualSystem
variable (E : Type) [Field E] [NumberField E] [IsCMField E]
namespace GlobalTheory.IndefiniteRowSideFullHecke.TraceFormDualSystem
theorem _root_.solution : IsPosSemidef (traceForm E) := by
  intro x
  simp only [traceForm, AddMonoidHom.mk'_apply]
  exact Finset.sum_nonneg fun τ _ => by
    rw [Complex.mul_conj, Complex.ofReal_re]
    exact Complex.normSq_nonneg _
end GlobalTheory.IndefiniteRowSideFullHecke.TraceFormDualSystem
