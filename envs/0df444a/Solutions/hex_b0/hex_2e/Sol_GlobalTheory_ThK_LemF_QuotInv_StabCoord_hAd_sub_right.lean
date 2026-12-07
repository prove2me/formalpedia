-- Prove2me | solution 1 for GlobalTheory.ThK.LemF.QuotInv.StabCoord.hAd_sub_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:25:49.899181+00:00
-- url     : https://prove2.me/submissions/cca08a36-f566-49ed-8687-d0590cb64b4c

import Mathlib
import Definitions.hex_5e.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StabAtPair
import Definitions.hex_fe.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousMatPair
import Theorems.hex_cd.hex_cb.Thm_GlobalTheory_ThK_LemF_QuotInv_StabCoord_hAd_add_right
import Theorems.hex_59.hex_92.Thm_GlobalTheory_ThK_LemF_QuotInv_StabCoord_hAd_neg_right

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.LemF GlobalTheory.ThK.LemF.QuotInv GlobalTheory.ThK.LemF.QuotInv.StabCoord
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.LemF.QuotInv
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ}
  {J : Matrix (Fin n) (Fin n) E}
namespace GlobalTheory.ThK.LemF.QuotInv.StabCoord
theorem _root_.solution (z w w' : Fin n → AE F E) : hAd σ J z (w - w') = hAd σ J z w - hAd σ J z w' := by
  rw [sub_eq_add_neg, hAd_add_right, hAd_neg_right, ← sub_eq_add_neg]
end GlobalTheory.ThK.LemF.QuotInv.StabCoord
