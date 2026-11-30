-- Prove2me | solution 1 for UnitaryFrameBall.Iso.ww_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T14:27:51.363205+00:00
-- url     : https://prove2.me/submissions/be667a38-c0bd-4a53-ac12-d39d1602d491

import Definitions.hex_6c.hex_80.Def_Development_WeilBound_CoreStatements_ArcCellEmbeddings_Imports
import Definitions.hex_2f.hex_72.Def_Development_WeilBound_CoreStatements_ArcCellEmbeddings_TraceVolumeDimensionStandard

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology Matrix Metric Set GlobalTheory.SUVol GlobalTheory.CompanionTheory.Ar.abelian₂
open scoped ENNReal NNReal Pointwise
noncomputable section
open UnitaryFrameBall UnitaryFrameBall.Iso
variable {ι : Type} {r : ℕ}
namespace UnitaryFrameBall.Iso
theorem _root_.solution {p q : ℂ} (hp : p = 1 ∨ p = -1) (hq : q = 1 ∨ q = -1) : ww p q * ww q p = q * p := by
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> simp [ww_self, ww_pm, ww_mp]
end UnitaryFrameBall.Iso
