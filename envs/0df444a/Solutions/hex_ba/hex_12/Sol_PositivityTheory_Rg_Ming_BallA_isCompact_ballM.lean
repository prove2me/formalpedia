-- Prove2me | solution 1 for PositivityTheory.Rg.Ming.BallA.isCompact_ballM
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T15:14:49.92691+00:00
-- url     : https://prove2.me/submissions/b9bdcbff-0529-4370-8b5e-e0f844478bff

import Definitions.hex_32.hex_e4.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_GermIntegrals_StepSt
import Definitions.hex_28.hex_e8.Def_Development_WeilBound_RepresentationTheoryGL_PointAveraging_MinkowskiBalls_IsCompactSupport
import Theorems.hex_2c.hex_96.Thm_PositivityTheory_Rg_Ming_BallA_isCompact_cb
import Theorems.hex_b8.hex_83.Thm_PositivityTheory_Rg_Ming_BallA_ballM_eq_pi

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
theorem _root_.solution (c : kˣ) (x₀ : Matrix (Fin n) (Fin r) k) : IsCompact (ballM c x₀) := by
  rw [ballM_eq_pi]
  exact isCompact_univ_pi (fun i => isCompact_univ_pi (fun l => isCompact_cb _ _))
end PositivityTheory.Rg.Ming.BallA
