-- Prove2me | solution 3 for GlobalTheory.Mem.R3.MjModel.embedding_one_apply_div_three
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:54:34.837014+00:00
-- url     : https://prove2.me/submissions/b1235fee-2d01-4774-890d-3b3f4845bccf

import Mathlib
import Definitions.hex_14.hex_9d.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MapSeqIndAll
import Definitions.hex_6c.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_EmbeddingOneApplyDivThree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField Formalism.L2.DIV Formalism.IndefR.Cx
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.MjModel
variable {K : Type} [Field K] [NumberField K] [StarRing K]
theorem solution (x : Fin 1 → ℚ) : map1 1 x = (x 0 : ℂ) / 3 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
