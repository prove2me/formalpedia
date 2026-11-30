-- Prove2me | solution 1 for PositivityTheory.Rg.Ming.BallA.isCompact_support
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T14:59:10.521703+00:00
-- url     : https://prove2.me/submissions/979886ba-e495-4cc8-8201-e03288d6de23

import Definitions.hex_32.hex_e4.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_GermIntegrals_StepSt
import Definitions.hex_28.hex_e8.Def_Development_WeilBound_RepresentationTheoryGL_PointAveraging_MinkowskiBalls_IsCompactSupport

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.ThetaGL ValuativeRel PositivityTheory.Tls2.Ming3
noncomputable section
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Ming PositivityTheory.Rg.Ming.BallA
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {n r : ℕ}
variable {M : Type} [TopologicalSpace M]
namespace PositivityTheory.Rg.Ming.BallA
theorem _root_.solution {f : M → ℂ} (hf : f ∈ SB M) : IsCompact (Function.support f) := by
  have hcl : IsClosed (Function.support f) := by
    have e : Function.support f = {x | f x = 0}ᶜ := by ext; simp
    rw [e]
    exact (hf.1.isOpen_fiber 0).isClosed_compl
  exact hf.2.isCompact.of_isClosed_subset hcl (subset_tsupport f)
end PositivityTheory.Rg.Ming.BallA
