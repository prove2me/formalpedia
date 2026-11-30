-- Prove2me | solution 1 for GlobalTheory.LvT.TwColumn.step0Tie_of_twTie
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T03:54:19.240347+00:00
-- url     : https://prove2.me/submissions/0c98cf40-da5f-4495-bb4e-a5f884b6cd69

import Mathlib
import Definitions.hex_9e.hex_25.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_FormsStable
import Definitions.hex_07.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FormsStableOfTgtEq
import Definitions.hex_de.hex_76.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LevelChainUOperatorCommutationOfPointPairLaw
import Definitions.hex_4f.hex_18.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExtInOfValIn
import Definitions.hex_fb.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LevelChainSharpColumnValuationOfStability
import Definitions.hex_60.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TupleChainSharpColumnValuationOfTwisted
import Definitions.hex_12.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_WtBoundsOfNonneg
import Definitions.hex_4f.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LevelChainSharpColumnValuationOfPointKernelLiftL
import Theorems.hex_27.hex_f5.Thm_GlobalTheory_LvT_OverT_tw
import Theorems.hex_d6.hex_02.Thm_GlobalTheory_LvT_SharedBy_Nlam_iff
import Theorems.hex_44.hex_3d.Thm_GlobalTheory_LvT_SharedBy_overT_iff
import Theorems.hex_5a.hex_c0.Thm_GlobalTheory_LvT_TwTie_Nlam_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Classical NumberField GlobalTheory.LvT
open Formalism.MainNotions.product_first_zeroth_parts (Ow tops wsum ten blk nfAll CSpan IntSpan Nm_succ wSh cTw)
noncomputable section
open GlobalTheory GlobalTheory.LvT GlobalTheory.LvT.TwColumn
variable {D : D7} {u : D.what₂.Word}
namespace GlobalTheory.LvT.TwColumn
theorem _root_.solution (Tw : TwForms D) (μ : D.what₂.Tup) (h : TwTie Tw u μ) (hU : UComm (own D u)) :
    Step0Tie Tw u μ := by
  intro w hw
  obtain ⟨ev, eF, hs⟩ := h
  have hwo : OverT (own D u) w := (hs.overT_iff w).1 ((OverT_tw Tw μ w).2 hw)
  refine ⟨hs.seen_eq w hwo, fun x hx => ?_⟩
  exact (TwTie.Nlam_iff ⟨ev, eF, hs⟩ hU hw x).2 hx
end GlobalTheory.LvT.TwColumn
