-- Prove2me | solution 1 for GlobalTheory.LvT.delSq_sgTr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:14:46.067149+00:00
-- url     : https://prove2.me/submissions/2c842a20-be6b-49d0-b445-a84ed823fe06

import Mathlib
import Definitions.hex_d2.hex_74.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LevelChainSharpColumnValuationOwnChainIff
import Definitions.hex_74.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ExistsBranchingCoordinatesIff
import Theorems.hex_b2.hex_bd.Thm_Formalism_MainNotions_product_first_zeroth_parts_natW_wSh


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
variable {D : D7} {u : D.what₂.Word}
variable {X : Ch D u}
namespace GlobalTheory.LvT
theorem _root_.solution (X : Ch D u) (R : Type) [CommRing R] (τ : D.what₂.Tau) :
    delSq R _ (sgTr X τ) = delSq R _ (X.fm.sg τ) := by
  unfold sgTr delSq
  rw [Formalism.MainNotions.product_first_zeroth_parts.natW_wSh]
end GlobalTheory.LvT
