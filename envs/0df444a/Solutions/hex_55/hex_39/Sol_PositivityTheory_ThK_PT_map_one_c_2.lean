-- Prove2me | solution 2 for PositivityTheory.ThK.PT.map_one_c
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T10:46:39.177408+00:00
-- url     : https://prove2.me/submissions/2a11d03f-674b-47d8-a281-ecda25b1e6f6

import Definitions.hex_52.hex_52.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_LocalDef
import Definitions.hex_8e.hex_bc.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_HypothesesAtTripleAlg
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThK PositivityTheory.ThK.PT
open scoped Matrix
open GlobalTheory.WeilM
variable {k : Type} [Field k] {K : Type} [CommRing K] [Algebra k K] {c : K →ₐ[k] K}
theorem solution {a : Type} [DecidableEq a] : (1 : Matrix a a K).map c = 1 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
