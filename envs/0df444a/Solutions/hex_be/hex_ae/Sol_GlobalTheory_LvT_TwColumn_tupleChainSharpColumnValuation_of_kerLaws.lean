-- Prove2me | solution 1 for GlobalTheory.LvT.TwColumn.tupleChainSharpColumnValuation_of_kerLaws
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:18:29.969131+00:00
-- url     : https://prove2.me/submissions/41f7de34-becf-445c-a03c-fd8202cdf58c

import Mathlib
import Definitions.hex_9e.hex_25.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_FormsStable
import Definitions.hex_07.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FormsStableOfTgtEq
import Definitions.hex_de.hex_76.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LevelChainUOperatorCommutationOfPointPairLaw
import Definitions.hex_4f.hex_18.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExtInOfValIn
import Definitions.hex_fb.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LevelChainSharpColumnValuationOfStability
import Definitions.hex_60.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TupleChainSharpColumnValuationOfTwisted
import Definitions.hex_12.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_WtBoundsOfNonneg
import Definitions.hex_4f.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LevelChainSharpColumnValuationOfPointKernelLiftL
import Theorems.hex_7b.hex_a9.Thm_GlobalTheory_LvT_TwColumn_step0Tie_of_twTie
import Theorems.hex_f4.hex_41.Thm_GlobalTheory_LvT_TwColumn_uComm_own_of_twTie
import Theorems.hex_12.hex_ac.Thm_GlobalTheory_LvT_TwColumn_tuple_chain_sharp_column_valuation
import Theorems.hex_fb.hex_21.Thm_GlobalTheory_LvT_formsStable_of_tgtEq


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
theorem _root_.solution (D : D7) (u : D.what₂.Word) (Tw : TwForms D) (μ : D.what₂.Tup) (h0 : TwTie Tw u μ)
    (Lv : LevTie (tw Tw u μ)) (Vt : ValTie Lv) (Kt : KerTie Lv) (hK : KerLaws Vt Kt)
    (hS : StabUnit (tw Tw u μ)) (hW : WtSigns (tw Tw u μ)) : TupleChainSharpColumnValuation Tw u μ := by

  have hF : FormsStable (tw Tw u μ) := formsStable_of_tgtEq D u _ Lv Kt hK.tgt
  have hUt : UComm (tw Tw u μ) :=
    ⟨fun v φ hφ => hF.1 0 (Nat.zero_le _) v φ hφ, fun v v' _ φ hφ => hF.2.1 0 (Nat.zero_le _) v v' φ hφ⟩
  exact tuple_chain_sharp_column_valuation D u Tw μ Lv Vt Kt hK hS hW
    (step0Tie_of_twTie Tw μ h0 (uComm_own_of_twTie Tw μ h0 hUt))
end GlobalTheory.LvT.TwColumn
