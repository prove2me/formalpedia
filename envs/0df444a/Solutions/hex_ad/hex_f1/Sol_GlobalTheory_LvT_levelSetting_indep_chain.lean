-- Prove2me | solution 1 for GlobalTheory.LvT.levelSetting_indep_chain
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T02:49:06.816102+00:00
-- url     : https://prove2.me/submissions/d99270bc-fd9e-4570-b766-65888abd9aca

import Mathlib
import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts
import Definitions.hex_b6.hex_ab.Def_Formalism_LocalRingCardinality_DataKerP
import Definitions.hex_0a.hex_2f.Def_Formalism_SharpRestriction_GlobalSchurBounds_GL3Theta
import Definitions.hex_d2.hex_74.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LevelChainSharpColumnValuationOwnChainIff
import Theorems.hex_a4.hex_dd.Thm_GlobalTheory_LvT_lam_indep
import Theorems.hex_19.hex_31.Thm_GlobalTheory_LvT_aTop_indep
import Theorems.hex_8e.hex_b9.Thm_GlobalTheory_LvT_bTop_indep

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
variable (Y : Ch D u)
namespace GlobalTheory.LvT
theorem _root_.solution (hT : X.A.T = Y.A.T) : HidaSetting X ↔ HidaSetting Y := by
  have hA : Alcove X ↔ Alcove Y := by
    unfold Alcove
    refine forall_congr' fun j => forall_congr' fun hj => forall_congr' fun τ => forall_congr' fun a =>
      forall_congr' fun b => ?_
    rw [lam_indep X Y j hj τ a, lam_indep X Y j hj τ b, hT]
  unfold HidaSetting amax
  rw [hA, hT, aTop_indep X Y, bTop_indep X Y]
end GlobalTheory.LvT
