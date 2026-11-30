-- Prove2me | solution 1 for PositivityTheory.Rg.Ming.BallA.prod_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T14:59:11.388876+00:00
-- url     : https://prove2.me/submissions/9c94ba1c-2286-43fd-83f1-4d8f2da65f3a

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
namespace PositivityTheory.Rg.Ming.BallA
theorem _root_.solution {ι : Type*} (s : Finset ι) (f : ι → kˣ) (hf : ∀ j, valuation k (f j : k) ≤ 1) {i : ι}
    (hi : i ∈ s) : valuation k ((∏ j ∈ s, f j : kˣ) : k) ≤ valuation k (f i : k) := by
  classical
  rw [Units.coe_prod, map_prod, ← Finset.mul_prod_erase s _ hi]
  exact mul_le_of_le_one_right' (Finset.prod_le_one' fun j _ => hf j)
end PositivityTheory.Rg.Ming.BallA
