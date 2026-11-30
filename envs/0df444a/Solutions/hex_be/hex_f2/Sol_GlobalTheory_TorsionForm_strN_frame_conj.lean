-- Prove2me | solution 1 for GlobalTheory.TorsionForm.strN_frame_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T22:08:40.176532+00:00
-- url     : https://prove2.me/submissions/c86277dc-5fab-4e40-b683-f88eb89cfb35

import Mathlib
import Definitions.hex_eb.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtMapApply
import Definitions.hex_d0.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtMapCompStatement
import Definitions.hex_52.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtMapOneStatement
import Definitions.hex_46.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiberConjugationStripInvariant
import Theorems.hex_f4.hex_96.Thm_GlobalTheory_TorsionForm_StrNConj_strN_fibMat_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Set GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.TorsionForm
theorem _root_.solution : ∀ {n g : ℕ} (a a' : Matrix (Fin g) (Fin g) ℂ), a' * a = 1 →
    ∀ K : Ext (n + n + g) →L[ℂ] Ext (n + n + g),
      strN (m := n + n) (extMap (fibMat n a) ∘L K ∘L extMap (fibMat n a')) = strN (m := n + n) K :=
  fun a a' h K => GlobalTheory.TorsionForm.StrNConj.strN_fibMat_conj a a' h K
end GlobalTheory.TorsionForm
