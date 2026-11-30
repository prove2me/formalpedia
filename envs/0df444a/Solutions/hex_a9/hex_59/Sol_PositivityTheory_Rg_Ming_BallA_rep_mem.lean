-- Prove2me | solution 1 for PositivityTheory.Rg.Ming.BallA.rep_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T15:14:12.776985+00:00
-- url     : https://prove2.me/submissions/781a934e-cf47-4077-9d28-3b5c055d6149

import Definitions.hex_32.hex_e4.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_GermIntegrals_StepSt
import Definitions.hex_28.hex_e8.Def_Development_WeilBound_RepresentationTheoryGL_PointAveraging_MinkowskiBalls_IsCompactSupport
import Theorems.hex_f5.hex_92.Thm_PositivityTheory_Rg_Ming_BallA_mem_ballM_self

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
theorem _root_.solution (c : kˣ) (y : Matrix (Fin n) (Fin r) k) : rep c y ∈ ballM c y :=
  Classical.epsilon_spec (p := fun z => z ∈ ballM c y) ⟨y, mem_ballM_self c y⟩
end PositivityTheory.Rg.Ming.BallA
