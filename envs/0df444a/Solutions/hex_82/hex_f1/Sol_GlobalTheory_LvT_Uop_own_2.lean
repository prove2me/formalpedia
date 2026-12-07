-- Prove2me | solution 2 for GlobalTheory.LvT.Uop_own
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:14:39.271579+00:00
-- url     : https://prove2.me/submissions/6e3805f6-3d18-498f-8f62-8b6b767cac01

import Mathlib
import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts
import Definitions.hex_b6.hex_ab.Def_Formalism_LocalRingCardinality_DataKerP
import Definitions.hex_0a.hex_2f.Def_Formalism_SharpRestriction_GlobalSchurBounds_GL3Theta
import Definitions.hex_d2.hex_74.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LevelChainSharpColumnValuationOwnChainIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LvT
open Formalism.BasicNotions Classical NumberField
open Formalism.MainNotions.product_first_zeroth_parts (Ow tops wsum ten blk nfAll CSpan IntSpan Nm_succ wSh cTw)
variable {D : D7} {u : D.what₂.Word} (X : Ch D u)
variable {X}
variable (D u)
theorem solution (i v) : Uop (own D u) i v = LT.Uop D u i v := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
