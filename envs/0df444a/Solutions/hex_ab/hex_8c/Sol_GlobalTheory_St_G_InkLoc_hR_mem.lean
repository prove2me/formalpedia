-- Prove2me | solution 1 for GlobalTheory.St.G.InkLoc.hR_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T04:40:08.583466+00:00
-- url     : https://prove2.me/submissions/e45dfa5b-cdb6-40c0-8855-bd83a45dd06e

import Mathlib
import Definitions.hex_d5.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SelfDualAt
import Definitions.hex_b8.hex_3f.Def_Formalism_LocalToGlobal_HermitianForms_TiedStep
import Definitions.hex_4b.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IntegralExtensionFiniteAdelesBasicProperties
import Definitions.hex_9a.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemAdelicSpanOfLatticeIffForallPlace
import Definitions.hex_d1.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdelicLatticeCarryIffForallPlace
import Definitions.hex_8f.hex_92.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdelicLatticeFrameConditionCharacterLocal
import Theorems.hex_2f.hex_64.Thm_GlobalTheory_St_G_InkLoc_hform_add_right
import Theorems.hex_a4.hex_3b.Thm_GlobalTheory_St_G_InkLoc_hform_smul_right
import Theorems.hex_b6.hex_06.Thm_GlobalTheory_St_G_InkLoc_hR_incl
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_5e.hex_30.Thm_GlobalTheory_LatticeStabLocal_IsComb_add
import Theorems.hex_dd.hex_cd.Thm_GlobalTheory_LatticeStabLocal_IsComb_smul
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
open Formalism.BasicNotions Formalism.UG Formalism.L2.Forms NumberField IsDedekindDomain Matrix GlobalTheory.St.G
open scoped TensorProduct
open Formalism.UG.P
namespace GlobalTheory.St.G.InkLoc
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}
private theorem sigR_mem_intAE' (σ : E →ₐ[F] E) {a : E ⊗[F] Ad F} (ha : a ∈ OAd F E) :
    sigR σ (Ad F) a ∈ OAd F E := by
  have ha' : a ∈ Subring.closure (Set.range (fun x : intOE E => (x : E) ⊗ₜ[F] (1 : Ad F)) ∪
      Set.range (fun z : intAd F => (1 : E) ⊗ₜ[F] (z : Ad F))) := ha
  have hle : Subring.closure (Set.range (fun x : intOE E => (x : E) ⊗ₜ[F] (1 : Ad F)) ∪
      Set.range (fun z : intAd F => (1 : E) ⊗ₜ[F] (z : Ad F))) ≤ (OAd F E).comap (sigR σ (Ad F)) := by
    rw [Subring.closure_le]
    rintro _ (⟨⟨x, hx⟩, rfl⟩ | ⟨⟨z, hz⟩, rfl⟩)
    · obtain ⟨e, rfl⟩ := hx
      show sigR σ (Ad F) ((algebraMap (𝓞 E) E e) ⊗ₜ[F] (1 : Ad F)) ∈ OAd F E
      have hσ : σ (algebraMap (𝓞 E) E e) ∈ intOE E :=
        ⟨NumberField.RingOfIntegers.mapRingHom (σ : E →+* E) e, rfl⟩
      have h1 : sigR σ (Ad F) ((algebraMap (𝓞 E) E e) ⊗ₜ[F] (1 : Ad F)) =
          (σ (algebraMap (𝓞 E) E e)) ⊗ₜ[F] (1 : Ad F) := rfl
      rw [h1]
      exact Subring.subset_closure (Or.inl ⟨⟨_, hσ⟩, rfl⟩)
    · show sigR σ (Ad F) ((1 : E) ⊗ₜ[F] (z : Ad F)) ∈ OAd F E
      have h1 : sigR σ (Ad F) ((1 : E) ⊗ₜ[F] (z : Ad F)) = (σ 1) ⊗ₜ[F] (z : Ad F) := rfl
      rw [h1, map_one]
      exact Subring.subset_closure (Or.inr ⟨⟨z, hz⟩, rfl⟩)
  exact hle ha'
private theorem hform_add_left_flag_measures {A : Type} [CommRing A] {ι : Type} [Fintype ι] (τ : A →+* A)
    (J : Matrix ι ι A) (u w x : ι → A) : hform τ J (u + w) x = hform τ J u x + hform τ J w x := by
  simp only [hform, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
private theorem hform_smul_left_flag_measures' {A : Type} [CommRing A] {ι : Type} [Fintype ι] (τ : A →+* A)
    (J : Matrix ι ι A) (a : A) (u x : ι → A) : hform τ J (a • u) x = τ a * hform τ J u x := by
  simp only [hform, Pi.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring
section Frame
variable {σ : E →ₐ[F] E} {J : Matrix (Fin n) (Fin n) E} {k : ℕ} {gp : Fin 2 → ℕ}
  {L : Submodule (𝓞 E) (Fin n → E)}
end Frame
end GlobalTheory.St.G.InkLoc
end

set_option autoImplicit false
open Formalism.BasicNotions Formalism.UG Formalism.L2.Forms NumberField IsDedekindDomain Matrix GlobalTheory.St.G
open scoped TensorProduct
open Formalism.UG.P
open GlobalTheory GlobalTheory.St GlobalTheory.St.G GlobalTheory.St.G.InkLoc
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}
namespace GlobalTheory.St.G.InkLoc
theorem _root_.solution (σ : E →ₐ[F] E) (J : Matrix (Fin n) (Fin n) E) (L : Submodule (𝓞 E) (Fin n → E))
    (hint : ∀ x ∈ L, x ∈ dualSet (σ : E →+* E) J L) {a b : Fin n → E ⊗[F] Ad F}
    (ha : a ∈ hat F L) (hb : b ∈ hat F L) : hR σ J (Ad F) a b ∈ OAd F E := by
  induction hb using Submodule.span_induction with
  | mem b' hb' =>
    obtain ⟨y', hy', rfl⟩ := hb'
    induction ha using Submodule.span_induction with
    | mem a' ha' =>
      obtain ⟨x', hx', rfl⟩ := ha'
      show hR σ J (Ad F) (fun i => inclE (F := F) (Ad F) (x' i)) (fun i => inclE (F := F) (Ad F) (y' i)) ∈ OAd F E
      rw [hR_incl]
      exact Subring.subset_closure (Or.inl ⟨⟨_, hint y' hy' x' hx'⟩, rfl⟩)
    | zero =>
      simp only [hR, hform, Pi.zero_apply, map_zero, zero_mul, Finset.sum_const_zero]
      exact Subring.zero_mem _
    | add a1 a2 _ _ h1 h2 =>
      simp only [hR] at h1 h2 ⊢
      rw [hform_add_left_flag_measures]
      exact Subring.add_mem _ h1 h2
    | smul c a1 _ h1 =>
      simp only [hR] at h1 ⊢
      rw [Subring.smul_def, hform_smul_left_flag_measures']
      exact Subring.mul_mem _ (sigR_mem_intAE' σ c.2) h1
  | zero =>
    simp only [hR, hform, Pi.zero_apply, mul_zero, Finset.sum_const_zero]
    exact Subring.zero_mem _
  | add b1 b2 _ _ h1 h2 =>
    simp only [hR] at h1 h2 ⊢
    rw [hform_add_right]
    exact Subring.add_mem _ h1 h2
  | smul c b1 _ h1 =>
    simp only [hR] at h1 ⊢
    rw [Subring.smul_def, hform_smul_right]
    exact Subring.mul_mem _ c.2 h1
end GlobalTheory.St.G.InkLoc
