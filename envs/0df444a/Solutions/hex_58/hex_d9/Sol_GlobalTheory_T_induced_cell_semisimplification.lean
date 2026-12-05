-- Prove2me | solution 1 for GlobalTheory.T.induced_cell_semisimplification
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:43:18.265026+00:00
-- url     : https://prove2.me/submissions/5a626c55-0e3b-490f-addb-76f32daa3350

import Mathlib
import Definitions.hex_35.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_InducedCellSemisimplification
import Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsCellOfIsSubquotient
import Definitions.hex_5d.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_InducedCellSemisimplificationStatement
import Theorems.hex_8b.hex_e8.Thm_GlobalTheory_CompanionTheory_Glob_cellSemisimplification
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
theorem solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k], GlobalTheory.SmGL.CellSemisimplification k := by
  first | exact @GlobalTheory.CompanionTheory.Glob.cellSemisimplification | exact GlobalTheory.CompanionTheory.Glob.cellSemisimplification | (intros; apply GlobalTheory.CompanionTheory.Glob.cellSemisimplification <;> assumption)
