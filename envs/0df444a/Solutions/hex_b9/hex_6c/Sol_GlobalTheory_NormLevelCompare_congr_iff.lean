-- Prove2me | solution 1 for GlobalTheory.NormLevelCompare.congr_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T20:00:11.607951+00:00
-- url     : https://prove2.me/submissions/11bd2071-86af-463d-8a1a-ba6d878c6138

import Mathlib
import Definitions.hex_bb.hex_97.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_AdelicScalarMultiplier
import Definitions.hex_2b.hex_bf.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_IdeleNormTraceForm
import Definitions.hex_c4.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdeleEquivOfLocal
import Theorems.hex_8b.hex_40.Thm_GlobalTheory_NormLevelCompare_cj_tr
import Theorems.hex_95.hex_be.Thm_GlobalTheory_NormLevelCompare_hat_iff
import Theorems.hex_8a.hex_42.Thm_GlobalTheory_NormLevelCompare_stab_iff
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
include he
omit [Module E W] [IsScalarTower ℚ E W]
namespace GlobalTheory.NormLevelCompare
theorem _root_.solution (L L' : Set W)
    (g : IndefiniteRowSideFullHecke.IdeleNormTraceForm.Adelic W ≃ₗ[IndefiniteRowSideFullHecke.IdeleNormTraceForm.Af] IndefiniteRowSideFullHecke.IdeleNormTraceForm.Adelic W) :
    cj e W g ∈ IndefiniteRowSideFullHecke.AdelicScalarMultiplier.congr (IndefiniteRowSideFullHecke.AdelicScalarMultiplier.hat L) (IndefiniteRowSideFullHecke.AdelicScalarMultiplier.hat L') ↔
      g ∈ IndefiniteRowSideFullHecke.IdeleNormTraceForm.congrAd L L' := by
  refine and_congr (stab_iff e he L g) ?_
  rw [(tr e W).surjective.forall]
  refine forall_congr' fun x => ?_
  rw [cj_tr, ← map_sub, hat_iff e he, hat_iff e he]
end GlobalTheory.NormLevelCompare
