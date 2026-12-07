-- Prove2me | solution 1 for PositivityTheory.RgUd.CellB.mem_box
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T01:07:36.435609+00:00
-- url     : https://prove2.me/submissions/feed3709-e78a-4cb9-a6f2-4ae649f7b850

import Mathlib
import Definitions.hex_a8.hex_df.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_OpenCellDecomposition_OpenCellBlockShapes_DistribHaarCharPi
import Definitions.hex_31.hex_3e.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_OpenCellDecomposition_OpenCellBlockShapes_IsBlockShapeOneAdd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.SmGL ValuativeRel
open scoped Pointwise
noncomputable section
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.CellB
variable {k : Type} [Field k]
variable {r m : ℕ}
variable [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace PositivityTheory.RgUd.CellB
theorem _root_.solution {ι : Type} {γ : ValueGroupWithZero k} {Y : ι → k} : Y ∈ box ι γ ↔ ∀ i, valuation k (Y i) ≤ γ := Iff.rfl
end PositivityTheory.RgUd.CellB
