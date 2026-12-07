-- Prove2me | solution 1 for PositivityTheory.RgUd.Cell.expLow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T03:06:53.21248+00:00
-- url     : https://prove2.me/submissions/56cac10d-fb05-40b7-af05-af8bf838bafd

import Definitions.hex_b6.hex_6b.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_OpenCellDecomposition_OpenCellUnipotents_OpenCell
import Definitions.hex_4b.hex_54.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_OpenCellDecomposition_PiTensorNontriviality_ExpLow
import Definitions.hex_df.hex_54.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_OpenCellDecomposition_OpenCell
import Theorems.hex_95.hex_82.Thm_PositivityTheory_RgUd_CellE_expLow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.Cell
variable (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace PositivityTheory.RgUd.Cell
theorem _root_.solution : PositivityTheory.RgUd.BesselSum k → PositivityTheory.RgUd.OpenCell k → PositivityTheory.RgUd.ExpLow k := PositivityTheory.RgUd.CellE.expLow k
end PositivityTheory.RgUd.Cell
