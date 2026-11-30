-- Prove2me | solution 1 for GlobalTheory.NormLevelCompare.simLevel_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T20:04:39.729221+00:00
-- url     : https://prove2.me/submissions/60034b87-80df-4c9c-acbb-a965a3c07d32

import Mathlib
import Definitions.hex_bb.hex_97.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_AdelicScalarMultiplier
import Definitions.hex_2b.hex_bf.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_IdeleNormTraceForm
import Definitions.hex_c4.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdeleEquivOfLocal
import Theorems.hex_a3.hex_7e.Thm_GlobalTheory_NormLevelCompare_similitude_iff
import Theorems.hex_b9.hex_6c.Thm_GlobalTheory_NormLevelCompare_congr_iff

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
include he
variable [Module (𝓞 E) W] [IsScalarTower (𝓞 E) E W]
namespace GlobalTheory.NormLevelCompare
theorem _root_.solution (h : W →ₗ[ℚ] W →ₗ[ℚ] E) (ξ : E) (Λ : Submodule (𝓞 E) W) (I : Ideal (𝓞 E))
    (g : IndefiniteRowSideFullHecke.IdeleNormTraceForm.Adelic W ≃ₗ[IndefiniteRowSideFullHecke.IdeleNormTraceForm.Af] IndefiniteRowSideFullHecke.IdeleNormTraceForm.Adelic W) :
    cj e W g ∈ IndefiniteRowSideFullHecke.AdelicScalarMultiplier.simLevel h ξ Λ I ↔
      g ∈ IndefiniteRowSideFullHecke.IdeleNormTraceForm.simLevel E (IndefiniteRowSideFullHecke.IdeleNormTraceForm.traceForm E ξ h) Λ I :=
  and_congr (similitude_iff e h ξ g) (congr_iff e he _ _ g)
end GlobalTheory.NormLevelCompare
