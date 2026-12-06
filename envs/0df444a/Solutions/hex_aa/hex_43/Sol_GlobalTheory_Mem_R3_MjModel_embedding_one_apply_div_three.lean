-- Prove2me | solution 1 for GlobalTheory.Mem.R3.MjModel.embedding_one_apply_div_three
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T06:59:52.771156+00:00
-- url     : https://prove2.me/submissions/5cc6df52-dca3-478f-a6a7-06a19e6908db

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
  exact rfl
