-- Prove2me | solution 1 for PositivityTheory.Rg.Ming.BallA.isClosed_ballM
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T15:27:45.672616+00:00
-- url     : https://prove2.me/submissions/d18d443d-52b8-4adc-b436-009a6986ee2b

import Definitions.hex_32.hex_e4.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_GermIntegrals_StepSt
import Definitions.hex_28.hex_e8.Def_Development_WeilBound_RepresentationTheoryGL_PointAveraging_MinkowskiBalls_IsCompactSupport
import Theorems.hex_f5.hex_92.Thm_PositivityTheory_Rg_Ming_BallA_mem_ballM_self
import Theorems.hex_c8.hex_70.Thm_PositivityTheory_Rg_Ming_BallA_isOpen_ballM
import Theorems.hex_05.hex_d0.Thm_PositivityTheory_Rg_Ming_BallA_disj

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
namespace PositivityTheory.Rg.Ming.BallA
theorem _root_.solution (c : kˣ) (x₀ : Matrix (Fin n) (Fin r) k) : IsClosed (ballM c x₀) := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro x hx
  exact ⟨ballM c x, fun y hy => disj hx y hy, isOpen_ballM c x, mem_ballM_self c x⟩
end PositivityTheory.Rg.Ming.BallA
