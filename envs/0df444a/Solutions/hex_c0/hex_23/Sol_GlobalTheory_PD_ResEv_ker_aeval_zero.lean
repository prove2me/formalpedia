-- Prove2me | solution 1 for GlobalTheory.PD.ResEv.ker_aeval_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T21:01:24.619312+00:00
-- url     : https://prove2.me/submissions/85db8789-792d-4817-8b0d-9b204f07c905

import Mathlib
import Definitions.hex_81.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DlogRatioVolumeFormNeZero
import Definitions.hex_e1.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardAffineOpenRingPolynomialEquivStatement
import Definitions.hex_34.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LaurentConstantTermEqEvalOriginChart
import Theorems.hex_4c.hex_b0.Thm_GlobalTheory_CechDR_SemiHom_coe_mOm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.CechDR.SemiHom.coe_mOm



set_option autoImplicit false
open GlobalTheory GlobalTheory.PD GlobalTheory.CechDR KaehlerDifferential
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PD GlobalTheory.PD.ResEv
open MvPolynomial
namespace GlobalTheory.PD.ResEv
theorem _root_.solution (k : Type) [Field k] (d : ℕ) :
    RingHom.ker (aeval (R := k) (fun _ : Fin d ↦ (0 : k))) = Ideal.span (Set.range X) := by
  apply le_antisymm
  · intro p hp
    rw [← Set.image_univ, MvPolynomial.mem_ideal_span_X_image]
    intro m hm
    by_contra h
    push_neg at h
    have hm0 : m = 0 := by ext i; simpa using h i (Set.mem_univ i)
    subst hm0
    rw [RingHom.mem_ker] at hp
    have : aeval (R := k) (fun _ : Fin d ↦ (0 : k)) p = coeff 0 p := by
      rw [show (fun _ : Fin d ↦ (0 : k)) = 0 from rfl, MvPolynomial.aeval_zero]
      simp [MvPolynomial.constantCoeff_eq]
    exact (mem_support_iff.mp hm) (this ▸ hp)
  · rw [Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    simp
end GlobalTheory.PD.ResEv
