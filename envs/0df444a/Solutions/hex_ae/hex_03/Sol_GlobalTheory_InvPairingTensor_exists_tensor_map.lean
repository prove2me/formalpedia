-- Prove2me | solution 1 for GlobalTheory.InvPairingTensor.exists_tensor_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T07:40:34.755009+00:00
-- url     : https://prove2.me/submissions/34d841d8-4910-4241-8102-befe1a245bda

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_4b.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockPolynomialsLocallyFiniteRationalWeightsStatement
import Definitions.hex_fb.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockOperatorsLieRepresentationCommuteStatement
import Definitions.hex_49.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsFiniteDimensionalForallMapMemStatement
import Definitions.hex_52.hex_63.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsLinearMapTensorOfPairing
import Definitions.hex_8e.hex_23.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsFiniteDimensionalKill
import Theorems.hex_06.hex_2a.Thm_GlobalTheory_InvPairingTensor_exists_real_parts
import Theorems.hex_05.hex_48.Thm_GlobalTheory_InvPairingTensor_inner_act_skew
import Theorems.hex_b3.hex_4c.Thm_GlobalTheory_InvPairingTensor_exists_frame
import Theorems.hex_07.hex_c4.Thm_GlobalTheory_InvPairingTensor_exists_finiteDimensional_kill
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_cb.hex_09.Thm_GlobalTheory_PairingTensor_contrL_tmul
import Theorems.hex_d5.hex_5c.Thm_GlobalTheory_PairingTensor_contrR_map
import Theorems.hex_9b.hex_4a.Thm_GlobalTheory_PairingTensor_contrR_tmul
import Theorems.hex_a9.hex_45.Thm_GlobalTheory_PairingTensor_eq_zero_of_contrR
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.PairingTensor.contrL_tmul
attribute [local simp] GlobalTheory.PairingTensor.contrR_tmul
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus


section
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible Formalism.L2.Theta GlobalTheory.PairingTensor Matrix
namespace GlobalTheory.InvPairingTensor
variable {p q : ℕ}
section Frame
variable {A H : Type} [AddCommGroup A] [Module ℂ A] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
end Frame
private theorem contrR_map_id {A B : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup B]
    [Module ℂ B] (l : B →ₗ[ℂ] ℂ) (b : Module.End ℂ B) (z : TensorProduct ℂ A B) :
    contrR l (TensorProduct.map LinearMap.id b z) = contrR (l ∘ₗ b) z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a x => simp
  | add z z' hz hz' => rw [map_add, map_add, hz, hz', map_add]
private theorem contrR_neg' {A B : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup B]
    [Module ℂ B] (l : B →ₗ[ℂ] ℂ) (z : TensorProduct ℂ A B) :
    contrR (-l) z = -contrR l z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a x => simp [neg_smul]
  | add z z' hz hz' => rw [map_add, map_add, hz, hz', neg_add]
end GlobalTheory.InvPairingTensor
end

set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible Formalism.L2.Theta GlobalTheory.PairingTensor Matrix
open GlobalTheory GlobalTheory.InvPairingTensor
variable {p q : ℕ}
namespace GlobalTheory.InvPairingTensor
theorem _root_.solution : ∀ (p q r s : ℕ) (T₂ : GrpData r s) (R₂ : DSRep T₂), AdmGK R₂.HK → ∀ (N : Type) [AddCommGroup N] [Module ℂ N] (B : Pol p q r s →ₗ[ℂ] R₂.HK.V →ₛₗ[starRingEnd ℂ] N), (∀ Z ∈ upq r s, ∀ P y, B (fockAct2 p q r s Z P) y + B P (R₂.HK.act Z y) = 0) → ∃ f : Pol p q r s →ₗ[ℂ] TensorProduct ℂ N R₂.HK.V, (∀ Y, f ∘ₗ fockAct2 p q r s Y = TensorProduct.map LinearMap.id (R₂.HK.act Y) ∘ₗ f) ∧ (∀ P y, B P y = TensorProduct.rid ℂ N (TensorProduct.map LinearMap.id (innerₛₗ ℂ (R₂.ι y) ∘ₗ R₂.ι) (f P))) ∧ ∀ (c : Module.End ℂ (Pol p q r s)) (a : Module.End ℂ N), (∀ P y, B (c P) y = a (B P y)) → f ∘ₗ c = TensorProduct.map a LinearMap.id ∘ₗ f := by
  intro p q r s T₂ R₂ hA N _ _ B hB
  classical
  let m : R₂.HK.V → R₂.HK.V →ₗ[ℂ] ℂ := fun y => innerₛₗ ℂ (R₂.ι y) ∘ₗ R₂.ι
  have hm : ∀ y x, m y x = inner ℂ (R₂.ι y) (R₂.ι x) := fun _ _ => rfl
  have huniq : ∀ t t' : TensorProduct ℂ N R₂.HK.V,
      (∀ y, contrR (m y) t = contrR (m y) t') → t = t' := by
    intro t t' h
    rw [← sub_eq_zero]
    refine eq_zero_of_contrR m (fun x hx => ?_) _ (fun y => ?_)
    · have h1 := hx x
      rw [hm, inner_self_eq_zero, ← map_zero R₂.ι] at h1
      exact R₂.ι_inj h1
    · rw [map_sub, h y, sub_self]
  have hex : ∀ P, ∃ t : TensorProduct ℂ N R₂.HK.V, ∀ y, B P y = contrR (m y) t := by
    intro P
    obtain ⟨E, hEfd, hE⟩ := exists_finiteDimensional_kill R₂ hA B hB P
    haveI := hEfd
    obtain ⟨n, a, haE, hfr⟩ := exists_frame R₂.ι R₂.ι_inj E
    refine ⟨∑ j, B P (a j) ⊗ₜ[ℂ] a j, fun y => ?_⟩
    have hperp : B P (y - ∑ j, inner ℂ (R₂.ι (a j)) (R₂.ι y) • a j) = 0 := by
      apply hE
      intro x hx
      have e1 : inner ℂ (R₂.ι y) (R₂.ι x) =
          ∑ j, inner ℂ (R₂.ι (a j)) (R₂.ι x) * inner ℂ (R₂.ι y) (R₂.ι (a j)) := by
        conv_lhs => rw [← hfr x hx]
        simp only [map_sum, map_smul, inner_sum, inner_smul_right]
      rw [map_sub, inner_sub_left, e1]
      simp only [map_sum, map_smul, sum_inner, inner_smul_left, inner_conj_symm]
      rw [sub_eq_zero]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    rw [map_sub, sub_eq_zero] at hperp
    rw [hperp, map_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [LinearMap.map_smulₛₗ, contrR_tmul, hm, inner_conj_symm]
  choose F hF using hex
  have hadd : ∀ P Q, F (P + Q) = F P + F Q := fun P Q => huniq _ _ fun y => by
    rw [map_add, ← hF, ← hF, ← hF, map_add, LinearMap.add_apply]
  have hsmul : ∀ (c : ℂ) P, F (c • P) = c • F P := fun c P => huniq _ _ fun y => by
    rw [map_smul, ← hF, ← hF, map_smul, LinearMap.smul_apply]
  let f : Pol p q r s →ₗ[ℂ] TensorProduct ℂ N R₂.HK.V :=
    { toFun := F, map_add' := hadd, map_smul' := fun c P => by simpa using hsmul c P }
  have hf : ∀ P, f P = F P := fun _ => rfl
  have hupq : ∀ Y ∈ upq r s, ∀ P,
      F (fockAct2 p q r s Y P) = TensorProduct.map LinearMap.id (R₂.HK.act Y) (F P) := by
    intro Y hY P
    refine huniq _ _ fun y => ?_
    rw [← hF, contrR_map_id]
    have hl : m y ∘ₗ R₂.HK.act Y = -m (R₂.HK.act Y y) := by
      refine LinearMap.ext fun x => ?_
      rw [LinearMap.comp_apply, LinearMap.neg_apply, hm, hm]
      exact eq_neg_of_add_eq_zero_left (inner_act_skew R₂ hY y x)
    rw [hl, contrR_neg', ← hF]
    exact eq_neg_of_add_eq_zero_left (hB Y hY P y)
  refine ⟨f, fun Y => ?_, fun P y => hF P y, fun c a hca => ?_⟩
  · obtain ⟨X1, Y1, hX1, hY1, -, hY⟩ := exists_real_parts Y
    refine LinearMap.ext fun P => ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hf, hf, hY, map_add, map_smul,
      LinearMap.add_apply, LinearMap.smul_apply, hadd, hsmul, hupq X1 hX1, hupq Y1 hY1, map_add,
      map_smul, TensorProduct.map_add_right, TensorProduct.map_smul_right, LinearMap.add_apply,
      LinearMap.smul_apply]
  · refine LinearMap.ext fun P => huniq _ _ fun y => ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hf, hf, ← hF, contrR_map, ← hF, hca]
end GlobalTheory.InvPairingTensor
