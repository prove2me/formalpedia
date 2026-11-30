-- Prove2me | solution 1 for GlobalTheory.LvT.TwColumn.levelChainSharpColumnValuation_of_pointKernelLiftLaws
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T05:32:56.022139+00:00
-- url     : https://prove2.me/submissions/44039425-a05c-4f36-b276-ec1474753c38

import Mathlib
import Definitions.hex_9e.hex_25.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_FormsStable
import Definitions.hex_07.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FormsStableOfTgtEq
import Definitions.hex_de.hex_76.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LevelChainUOperatorCommutationOfPointPairLaw
import Definitions.hex_4f.hex_18.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExtInOfValIn
import Definitions.hex_fb.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LevelChainSharpColumnValuationOfStability
import Definitions.hex_60.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TupleChainSharpColumnValuationOfTwisted
import Definitions.hex_12.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_WtBoundsOfNonneg
import Definitions.hex_4f.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LevelChainSharpColumnValuationOfPointKernelLiftL
import Theorems.hex_a2.hex_a3.Thm_GlobalTheory_LvT_UKS_ukSharp
import Theorems.hex_fb.hex_21.Thm_GlobalTheory_LvT_formsStable_of_tgtEq
import Theorems.hex_ca.hex_bc.Thm_GlobalTheory_LvT_levelChainSharpColumnValuation_of_stability
import Theorems.hex_d4.hex_4a.Thm_GlobalTheory_LvT_levelChainUOperatorCommutation_of_pointPairLaw
import Theorems.hex_48.hex_d4.Thm_GlobalTheory_LvT_wtBounds_of_nonneg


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
theorem _root_.solution (X : Ch D u) (Lv : LevTie X) (Vt : ValTie Lv) (Kt : KerTie Lv) (hK : KerLaws Vt Kt)
    (hS : StabUnit X) (hW : WtSigns X) : Conclusion5Sharp X := by
  have hB : WtBounds X := wtBounds_of_nonneg D u X hW.1 hW.2
  exact levelChainSharpColumnValuation_of_stability D u X (formsStable_of_tgtEq D u X Lv Kt hK.tgt)
    (levelChainUOperatorCommutation_of_pointPairLaw D u X Lv Kt hK.tgt hK.uk) (UKS.ukSharp D u X Lv Vt Kt hK hS hB) hB
end GlobalTheory.LvT.TwColumn
