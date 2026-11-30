-- Prove2me | solution 1 for GlobalTheory.SnMass.VolN.CovH.exists_basis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T04:22:58.479596+00:00
-- url     : https://prove2.me/submissions/b3b6c694-bbef-4c84-9216-ee1742328132

import Mathlib
import Definitions.hex_68.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsVolData
import Definitions.hex_61.hex_88.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurePreservingOfBall
import Definitions.hex_21.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FrameDualTupleIdealsCastAdd
import Definitions.hex_ce.hex_43.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IntegralUnipotentMiddleRowMemHomLattice
import Definitions.hex_db.hex_98.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CovolumeInverseDifferentPowMulLattice
import Definitions.hex_4c.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CovolumeMiddleLatticeHomLatticeIdeal
import Theorems.hex_21.hex_5c.Thm_GlobalTheory_SnMass_VolN_CovH_form_add_left
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_6b.hex_42.Thm_GlobalTheory_mem_prodLpLattice
import Theorems.hex_63.hex_e7.Thm_P2M_GlobalTheory_SnMass_VolN_form_smul_left__355df9c79b52
import Theorems.hex_5b.hex_db.Thm_P2M_GlobalTheory_SnMass_VolN_form_sum_left__ea33744c770a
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
attribute [local simp] GlobalTheory.mem_prodLpLattice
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



set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgAlg GlobalTheory.SgGlob GlobalTheory.SnMass GlobalTheory.SnMass.VolN
open scoped TensorProduct ENNReal nonZeroDivisors
open GlobalTheory GlobalTheory.SnMass GlobalTheory.SnMass.VolN GlobalTheory.SnMass.VolN.CovH
open GlobalTheory.HomCovolume GlobalTheory.SnMass.FrameDual GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase
variable {E : Type} [Field E] {n : ℕ} (σ : E →+* E) (J : Matrix (Fin n) (Fin n) E)
namespace GlobalTheory.SnMass.VolN.CovH
theorem _root_.solution {r m : ℕ} (hn : n = 2 * r + m) (e g : Fin r → Fin n → E)
    (hge : ∀ c d, form σ J (g c) (e d) = if c = d then 1 else 0)
    (heg : ∀ c d, form σ J (e c) (g d) = if c = d then 1 else 0)
    (hee : ∀ c d, form σ J (e c) (e d) = 0) (hgg : ∀ c d, form σ J (g c) (g d) = 0) :
    ∃ (Y : Matrix (Fin n) (Fin m) E) (Ly : Matrix (Fin m) (Fin n) E), Ly * Y = 1 ∧
      ∀ t, (∀ b, form σ J t (e b) = 0 ∧ form σ J t (g b) = 0) ↔ ∃ u, Y *ᵥ u = t := by
  classical
  let Φ : (Fin n → E) →ₗ[E] (Fin r → E) × (Fin r → E) :=
    { toFun := fun t => (fun b => form σ J t (e b), fun b => form σ J t (g b))
      map_add' := fun x y => by
        ext b <;> simp [form_add_left]
      map_smul' := fun c x => by
        ext b <;> simp [form_smul_left'] }
  have hs : Function.Surjective Φ := by
    rintro ⟨a, b⟩
    refine ⟨∑ c, a c • g c + ∑ c, b c • e c, ?_⟩
    refine Prod.ext (funext fun d => ?_) (funext fun d => ?_)
    · change form σ J _ (e d) = a d
      simp [form_add_left, form_sum_left', form_smul_left', hge, hee]
    · change form σ J _ (g d) = b d
      simp [form_add_left, form_sum_left', form_smul_left', heg, hgg]
  have hk : Module.finrank E (LinearMap.ker Φ) = m := by
    have h := LinearMap.finrank_range_add_finrank_ker Φ
    rw [LinearMap.range_eq_top.2 hs, finrank_top] at h
    simp only [Module.finrank_prod, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h
    omega
  let ee : (Fin m → E) ≃ₗ[E] LinearMap.ker Φ := LinearEquiv.ofFinrankEq _ _ (by simp [hk])
  let ι : (Fin m → E) →ₗ[E] (Fin n → E) := (LinearMap.ker Φ).subtype ∘ₗ ee.toLinearMap
  have hι : LinearMap.ker ι = ⊥ := by
    refine LinearMap.ker_eq_bot.2 fun x y h => ee.injective (Subtype.ext h)
  obtain ⟨gg, hgg'⟩ := ι.exists_leftInverse_of_injective hι
  refine ⟨LinearMap.toMatrix' ι, LinearMap.toMatrix' gg, ?_, fun t => ?_⟩
  · rw [← LinearMap.toMatrix'_comp, hgg', LinearMap.toMatrix'_id]
  · constructor
    · intro h
      have ht : t ∈ LinearMap.ker Φ := by
        refine Prod.ext (funext fun b => (h b).1) (funext fun b => (h b).2)
      refine ⟨ee.symm ⟨t, ht⟩, ?_⟩
      rw [LinearMap.toMatrix'_mulVec]
      simp [ι]
    · rintro ⟨u, rfl⟩ b
      rw [LinearMap.toMatrix'_mulVec]
      have h : Φ (ι u) = 0 := (ee u).2
      exact ⟨congrFun (congrArg Prod.fst h) b, congrFun (congrArg Prod.snd h) b⟩
end GlobalTheory.SnMass.VolN.CovH
