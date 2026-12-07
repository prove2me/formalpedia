-- Prove2me | solution 2 for GlobalTheory.Mem.R3.MjModel.embedding_one_apply_div_three
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T13:29:49.181953+00:00
-- url     : https://prove2.me/submissions/26036715-2240-4f3a-bc9a-1eec8afa2b86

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
namespace GlobalTheory.Mem.R3.MjModel
theorem _root_.solution (x : Fin 1 → ℚ) : map1 1 x = (x 0 : ℂ) / 3 := rfl
end GlobalTheory.Mem.R3.MjModel
