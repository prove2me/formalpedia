-- Prove2me | solution 1 for GlobalTheory.LoopC.Partner.finrank_orth_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T03:41:08.182602+00:00
-- url     : https://prove2.me/submissions/7875d93f-a4e3-44af-aa2e-a2dd9086afc6

import Mathlib
import Definitions.hex_93.hex_91.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CongruenceAtSplitFrobeniusHolds
import Definitions.hex_6c.hex_a9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AbsoluteAmplitudeSecondOfSource
import Definitions.hex_70.hex_37.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowMinor
import Definitions.hex_43.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemOfPerpPerp
import Definitions.hex_9e.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DefiniteLatticeDiscriminantModuleCardDetSq
import Definitions.hex_58.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUniquePlace
import Definitions.hex_b6.hex_43.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CardLeOfSpan
import Definitions.hex_a5.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsPartnerLift
import Theorems.hex_3b.hex_67.Thm_GlobalTheory_LoopC_Partner_Xplus_inf
import Theorems.hex_95.hex_20.Thm_GlobalTheory_LoopC_Partner_sup_inf_orth
import Theorems.hex_e9.hex_3b.Thm_GlobalTheory_LoopC_Partner_finrank_Xplus
import Theorems.hex_42.hex_f8.Thm_Formalism_ThetaLiftIndependence_FiniteFieldPlancherel_orth


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
open scoped Classical
open GlobalTheory GlobalTheory.LoopC GlobalTheory.LoopC.Partner
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T T' : E}
namespace GlobalTheory.LoopC.Partner
theorem _root_.solution (F : FlagG S r T) (F' : FlagG S r T') (hG : Gflag F F' ≠ 0) (hT : T ≠ 0) (hT' : T' ≠ 0) :
    finrank E (orth S (F.Xplus ⊔ F'.Xplus)) + 2 * (r + 1) ≤ finrank E S.V := by
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq F.Xplus F'.Xplus
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq (F.Xplus ⊔ F'.Xplus) (orth S (F.Xplus ⊔ F'.Xplus))
  rw [Xplus_inf F F' hG, finrank_bot, finrank_Xplus F hT, finrank_Xplus F' hT'] at h1
  rw [sup_inf_orth F F' hG, finrank_bot] at h2
  have h3 := Submodule.finrank_le ((F.Xplus ⊔ F'.Xplus) ⊔ orth S (F.Xplus ⊔ F'.Xplus))
  omega
end GlobalTheory.LoopC.Partner
