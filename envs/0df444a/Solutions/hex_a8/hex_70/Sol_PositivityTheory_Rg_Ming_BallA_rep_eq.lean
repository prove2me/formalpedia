-- Prove2me | solution 1 for PositivityTheory.Rg.Ming.BallA.rep_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T15:14:11.666377+00:00
-- url     : https://prove2.me/submissions/d324138b-7193-46b1-b54f-a1fc24f9793b

import Definitions.hex_32.hex_e4.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_GermIntegrals_StepSt
import Definitions.hex_28.hex_e8.Def_Development_WeilBound_RepresentationTheoryGL_PointAveraging_MinkowskiBalls_IsCompactSupport
import Theorems.hex_18.hex_52.Thm_PositivityTheory_Rg_Ming_BallA_ballM_eq_of_mem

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
theorem _root_.solution {c : kˣ} {y y' : Matrix (Fin n) (Fin r) k} (h : y' ∈ ballM c y) : rep c y' = rep c y := by
  unfold rep
  rw [ballM_eq_of_mem h]
end PositivityTheory.Rg.Ming.BallA
