-- Prove2me | solution 1 for GlobalTheory.PDForm.LiftRes.liftOneFormsToCompatible_bijective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T06:00:37.899824+00:00
-- url     : https://prove2.me/submissions/a6faa346-fd4a-4271-b548-b0f1690075c6

import Mathlib
import Definitions.hex_bb.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivPowerCompatTwoFormDerivativeCompOneForm
import Definitions.hex_fc.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivPowerCompatRelFiltrationTwoSidedRelEqBotOfBasStatement
import Definitions.hex_61.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompatibleFormsCochainsEqDeRhamCochainsSmoothLif
import Theorems.hex_6b.hex_e2.Thm_GlobalTheory_PDForm_LiftRes_smoothLift_compatibleOneForms_mk_injective
import Theorems.hex_97.hex_ba.Thm_GlobalTheory_PDForm_LiftRes_smoothLift_oneFormsComparison_left_inv
import Theorems.hex_ab.hex_8a.Thm_GlobalTheory_PDForm_LiftRes_smoothLift_oneFormsComparison_right_inv
import Theorems.hex_5f.hex_e9.Thm_GlobalTheory_PDForm_LiftRes_liftOneFormsToCompatible_apply
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_28.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_f1
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_ad.hex_b1.Thm_GlobalTheory_CatCoh_H1_mk_surjective
import Theorems.hex_4f.hex_f3.Thm_GlobalTheory_CatCoh_H2_mk_surjective
import Theorems.hex_3a.hex_53.Thm_GlobalTheory_CechDR_Hyp1_mk_surjective
import Theorems.hex_80.hex_54.Thm_GlobalTheory_CechDR_Hyp2_mk_surjective
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry KaehlerDifferential DividedPowers ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.CxCoh GlobalTheory.PDA GlobalTheory.PDForm GlobalTheory.SmoothLift
open GlobalTheory GlobalTheory.PDForm GlobalTheory.PDForm.LiftRes
variable {D : Data} (Λ : Lift D)
namespace GlobalTheory.PDForm.LiftRes
theorem _root_.solution (U : AffOp D.X) : Function.Bijective (f1 Λ U) := by
  refine ⟨fun x y h ↦ ?_, fun z ↦ ?_⟩
  · rw [liftOneFormsToCompatible_apply, liftOneFormsToCompatible_apply] at h
    have := congrArg (semiInv Λ U).m1 (smoothLift_compatibleOneForms_mk_injective Λ U h)
    rwa [smoothLift_oneFormsComparison_left_inv, smoothLift_oneFormsComparison_left_inv] at this
  · obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    exact ⟨(semiInv Λ U).m1 z, congrArg _ (smoothLift_oneFormsComparison_right_inv Λ U z)⟩
end GlobalTheory.PDForm.LiftRes
