-- Prove2me | solution 1 for GlobalTheory.T.isExt_Uop_finsum_inc_of_isExt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T04:03:10.573905+00:00
-- url     : https://prove2.me/submissions/d4adc5e7-9e6c-4f5a-9c8d-2aec6a1afb35

import Mathlib
import Definitions.hex_3c.hex_91.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UopIsExt
import Definitions.hex_9e.hex_25.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_FormsStable
import Definitions.hex_92.hex_af.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UopIsExtStatement
import Theorems.hex_31.hex_ba.Thm_GlobalTheory_LvT_uop_isExt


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
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (u : D.what₂.Word) (X : Ch D u) (i : ℕ) (M : PtModel X i) (v : X.A.vT) (φ : Fn X i) (Φ : M.Pt → M.Val), M.IsExt φ Φ → M.IsExt (Uop X i v φ) (fun p => ∑ᶠ p₁ ∈ {p₁ | M.Inc v p p₁}, Φ p₁) := by
  first | exact @GlobalTheory.LvT.uop_isExt | exact GlobalTheory.LvT.uop_isExt | (intros; apply GlobalTheory.LvT.uop_isExt <;> assumption)
end _root_.GlobalTheory.T
