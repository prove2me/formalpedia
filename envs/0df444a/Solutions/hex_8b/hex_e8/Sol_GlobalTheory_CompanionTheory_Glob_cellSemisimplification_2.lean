-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.Glob.cellSemisimplification
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-19T00:33:07.360677+00:00
-- url     : https://prove2.me/submissions/615f2629-daf4-4a4c-999e-284312a7246f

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

namespace GlobalTheory.CompanionTheory.Glob
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k], GlobalTheory.SmGL.CellSemisimplification k :=
  GlobalTheory.SmGL.CellSemis.cellSemisimplification GlobalTheory.T.bernstein_zelevinsky_finiteness
end GlobalTheory.CompanionTheory.Glob
