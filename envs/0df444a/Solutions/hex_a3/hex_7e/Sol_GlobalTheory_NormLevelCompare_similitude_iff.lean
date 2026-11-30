-- Prove2me | solution 1 for GlobalTheory.NormLevelCompare.similitude_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T19:50:23.923976+00:00
-- url     : https://prove2.me/submissions/8bfff6be-6c69-4f01-8912-5cb62fb05de7

import Mathlib
import Definitions.hex_bb.hex_97.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_AdelicScalarMultiplier
import Definitions.hex_2b.hex_bf.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_IdeleNormTraceForm
import Definitions.hex_c4.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdeleEquivOfLocal
import Theorems.hex_af.hex_f7.Thm_GlobalTheory_NormLevelCompare_linear_iff
import Theorems.hex_c7.hex_4f.Thm_GlobalTheory_NormLevelCompare_multiplier_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.NormLevelCompare
variable (e : IndefiniteRowSideFullHecke.IdeleNormTraceForm.Af ≃ₐ[ℚ] IndefiniteRowSideFullHecke.AdelicScalarMultiplier.Af)
  (he : ∀ a, e a ∈ IndefiniteRowSideFullHecke.AdelicScalarMultiplier.zHat ↔ a ∈ IndefiniteRowSideFullHecke.IdeleNormTraceForm.Zhat)
variable {E : Type} [Field E] [NumberField E]
  {W : Type} [AddCommGroup W] [Module ℚ W] [Module E W] [IsScalarTower ℚ E W]
namespace GlobalTheory.NormLevelCompare
theorem _root_.solution (h : W →ₗ[ℚ] W →ₗ[ℚ] E) (ξ : E)
    (g : IndefiniteRowSideFullHecke.IdeleNormTraceForm.Adelic W ≃ₗ[IndefiniteRowSideFullHecke.IdeleNormTraceForm.Af] IndefiniteRowSideFullHecke.IdeleNormTraceForm.Adelic W) :
    cj e W g ∈ IndefiniteRowSideFullHecke.AdelicScalarMultiplier.simGroup h ξ ↔
      g ∈ IndefiniteRowSideFullHecke.IdeleNormTraceForm.similitudeAd E (IndefiniteRowSideFullHecke.IdeleNormTraceForm.traceForm E ξ h) := by
  refine and_congr (linear_iff e g) ?_
  change (∃ ν, IndefiniteRowSideFullHecke.AdelicScalarMultiplier.HasMultiplier _ (cj e W g) ν) ↔ ∃ ν, IndefiniteRowSideFullHecke.IdeleNormTraceForm.HasMultiplier _ g ν
  rw [(ue e).surjective.exists]
  exact exists_congr fun ν => multiplier_iff e _ g ν
end GlobalTheory.NormLevelCompare
