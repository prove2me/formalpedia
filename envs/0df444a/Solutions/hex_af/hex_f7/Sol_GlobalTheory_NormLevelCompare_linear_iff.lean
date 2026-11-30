-- Prove2me | solution 1 for GlobalTheory.NormLevelCompare.linear_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T19:43:06.073454+00:00
-- url     : https://prove2.me/submissions/f58b484d-141b-4edc-8bd8-e6f3accdeb38

import Mathlib
import Definitions.hex_bb.hex_97.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_AdelicScalarMultiplier
import Definitions.hex_2b.hex_bf.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_IdeleNormTraceForm
import Definitions.hex_c4.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdeleEquivOfLocal
import Theorems.hex_70.hex_3f.Thm_GlobalTheory_NormLevelCompare_tr_baseChange
import Theorems.hex_8b.hex_40.Thm_GlobalTheory_NormLevelCompare_cj_tr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.NormLevelCompare.cj_tr

set_option autoImplicit false
open NumberField IsDedekindDomain TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.NormLevelCompare
variable (e : IndefiniteRowSideFullHecke.IdeleNormTraceForm.Af ≃ₐ[ℚ] IndefiniteRowSideFullHecke.AdelicScalarMultiplier.Af)
  (he : ∀ a, e a ∈ IndefiniteRowSideFullHecke.AdelicScalarMultiplier.zHat ↔ a ∈ IndefiniteRowSideFullHecke.IdeleNormTraceForm.Zhat)
variable {E : Type} [Field E] [NumberField E]
  {W : Type} [AddCommGroup W] [Module ℚ W] [Module E W] [IsScalarTower ℚ E W]
namespace GlobalTheory.NormLevelCompare
theorem _root_.solution (g : IndefiniteRowSideFullHecke.IdeleNormTraceForm.Adelic W ≃ₗ[IndefiniteRowSideFullHecke.IdeleNormTraceForm.Af] IndefiniteRowSideFullHecke.IdeleNormTraceForm.Adelic W) :
    cj e W g ∈ IndefiniteRowSideFullHecke.AdelicScalarMultiplier.adelicGL E W ↔ g ∈ IndefiniteRowSideFullHecke.IdeleNormTraceForm.linearAd E W := by
  refine forall_congr' fun a => ?_
  rw [(tr e W).surjective.forall]
  refine forall_congr' fun x => ?_
  unfold IndefiniteRowSideFullHecke.AdelicScalarMultiplier.adelicScalar IndefiniteRowSideFullHecke.IdeleNormTraceForm.adelicSmul
  rw [tr_baseChange, cj_tr, cj_tr, tr_baseChange]
  exact (tr e W).injective.eq_iff
end GlobalTheory.NormLevelCompare
