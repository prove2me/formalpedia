-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Glob.cellSemisimplification
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:40:07.992575+00:00
-- url     : https://prove2.me/submissions/110eb83f-88d7-4248-862f-f04338db6f3d

import Mathlib
import Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsCellOfIsSubquotient
import Definitions.hex_5d.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GeometricLemmaCellSemisimplificationGL
import Definitions.hex_5f.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_BernsteinZelevinskyFinitenessStatement
import Definitions.hex_35.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_InducedCellSemisimplification
import Theorems.hex_4d.hex_57.Thm_GlobalTheory_SmGL_CellSemis_cellSemisimplification
import Theorems.hex_af.hex_fc.Thm_GlobalTheory_T_bernstein_zelevinsky_finiteness

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
theorem solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k], GlobalTheory.SmGL.CellSemisimplification k := by
  exact GlobalTheory.SmGL.CellSemis.cellSemisimplification GlobalTheory.T.bernstein_zelevinsky_finiteness
