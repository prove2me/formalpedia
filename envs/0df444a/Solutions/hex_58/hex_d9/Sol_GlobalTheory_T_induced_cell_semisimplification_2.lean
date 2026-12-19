-- Prove2me | solution 2 for GlobalTheory.T.induced_cell_semisimplification
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-19T00:36:37.780226+00:00
-- url     : https://prove2.me/submissions/aa46670c-be12-4f7f-b27a-c7ef9c73b585

import Mathlib
import Definitions.hex_35.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_InducedCellSemisimplification
import Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsCellOfIsSubquotient
import Definitions.hex_5d.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_InducedCellSemisimplificationStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_8b.hex_e8.Thm_GlobalTheory_CompanionTheory_Glob_cellSemisimplification
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_4d.hex_57.Thm_GlobalTheory_SmGL_CellSemis_cellSemisimplification


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k], GlobalTheory.SmGL.CellSemisimplification k := by
  first | exact @GlobalTheory.CompanionTheory.Glob.cellSemisimplification | exact GlobalTheory.CompanionTheory.Glob.cellSemisimplification | (intros; apply GlobalTheory.CompanionTheory.Glob.cellSemisimplification <;> assumption)
end _root_.GlobalTheory.T
