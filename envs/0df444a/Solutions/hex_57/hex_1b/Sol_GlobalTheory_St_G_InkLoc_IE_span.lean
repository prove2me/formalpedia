-- Prove2me | solution 1 for GlobalTheory.St.G.InkLoc.IE_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T04:29:38.684868+00:00
-- url     : https://prove2.me/submissions/54bec7a8-2e76-4a88-beb4-1aff6c1cb405

import Mathlib
import Definitions.hex_d5.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SelfDualAt
import Definitions.hex_b8.hex_3f.Def_Formalism_LocalToGlobal_HermitianForms_TiedStep
import Definitions.hex_4b.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IntegralExtensionFiniteAdelesBasicProperties
import Definitions.hex_9a.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemAdelicSpanOfLatticeIffForallPlace
import Definitions.hex_d1.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdelicLatticeCarryIffForallPlace
import Definitions.hex_8f.hex_92.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdelicLatticeFrameConditionCharacterLocal
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_9d.hex_32.Thm_Formalism_UG_P_afsplitIE_tmul
import Theorems.hex_45.hex_27.Thm_Formalism_UG_P_afsplitI_mem_intAd
import Theorems.hex_07.hex_3e.Thm_Formalism_UG_P_afsplit_decomp
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_5e.hex_30.Thm_GlobalTheory_LatticeStabLocal_IsComb_add
import Theorems.hex_f3.hex_37.Thm_GlobalTheory_LatticeStabLocal_IsComb_neg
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
private theorem afsplitIE_mem_OAd' (v : HeightOneSpectrum (𝓞 F)) {a : E ⊗[F] v.adicCompletion F}
    (ha : a ∈ intV E v) : afsplitIE v a ∈ OAd F E := by
  have ha' : a ∈ Subring.closure (Set.range (fun x : intOE E => (x : E) ⊗ₜ[F] (1 : v.adicCompletion F)) ∪
      Set.range (fun z : (v.adicCompletionIntegers F).toSubring => (1 : E) ⊗ₜ[F] (z : v.adicCompletion F))) := ha
  have hone : afsplitI v (1 : v.adicCompletion F) ∈ intAd F := afsplitI_mem_intAd v 1 (one_mem _)
  clear ha
  induction ha' using Subring.closure_induction with
  | mem x hx =>
    rcases hx with ⟨⟨x, hx⟩, rfl⟩ | ⟨⟨z, hz⟩, rfl⟩
    · show afsplitIE v ((x : E) ⊗ₜ[F] (1 : v.adicCompletion F)) ∈ OAd F E
      rw [afsplitIE_tmul]
      have hsplit : ((x : E) ⊗ₜ[F] afsplitI v (1 : v.adicCompletion F) : E ⊗[F] Ad F) =
          ((x : E) ⊗ₜ[F] (1 : Ad F)) * ((1 : E) ⊗ₜ[F] afsplitI v (1 : v.adicCompletion F)) := by
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      rw [hsplit]
      exact Subring.mul_mem _ (Subring.subset_closure (Or.inl ⟨⟨x, hx⟩, rfl⟩))
        (Subring.subset_closure (Or.inr ⟨⟨_, hone⟩, rfl⟩))
    · show afsplitIE v ((1 : E) ⊗ₜ[F] (z : v.adicCompletion F)) ∈ OAd F E
      rw [afsplitIE_tmul]
      exact Subring.subset_closure (Or.inr ⟨⟨_, afsplitI_mem_intAd v z hz⟩, rfl⟩)
  | zero =>
    rw [map_zero]
    exact Subring.zero_mem _
  | one =>
    rw [Algebra.TensorProduct.one_def, afsplitIE_tmul]
    exact Subring.subset_closure (Or.inr ⟨⟨_, hone⟩, rfl⟩)
  | add x y _ _ hx hy =>
    rw [map_add]
    exact Subring.add_mem _ hx hy
  | neg x _ hx =>
    rw [map_neg]
    exact Subring.neg_mem _ hx
  | mul x y _ _ hx hy =>
    rw [map_mul]
    exact Subring.mul_mem _ hx hy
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
theorem _root_.solution (v : HeightOneSpectrum (𝓞 F)) {k : ℕ} (b : Fin k → Fin n → E ⊗[F] Ad F) (T : Set (Fin k))
    {s : Fin n → E ⊗[F] v.adicCompletion F}
    (hs : s ∈ Submodule.span (intV E v) ((fun j => prVec v (b j)) '' T)) :
    (fun i => afsplitIE v (s i)) ∈ Submodule.span (OAd F E) (b '' T) := by
  induction hs using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨j, hj, rfl⟩ := hz
    have h0 : (fun i => afsplitIE v (prVec v (b j) i)) =
        (⟨afsplitEps E v, afsplitIE_mem_OAd' v (Subring.one_mem _)⟩ : OAd F E) • b j := by
      funext i
      show afsplitIE v (prV (E := E) v (b j i)) = afsplitEps E v * b j i
      exact afsplit_decomp v (b j i)
    show (fun i => afsplitIE v (prVec v (b j) i)) ∈ _
    rw [h0]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, hj, rfl⟩)
  | zero =>
    have h0 : (fun i => afsplitIE v ((0 : Fin n → E ⊗[F] v.adicCompletion F) i)) = 0 := by
      funext i
      simp
    rw [h0]
    exact Submodule.zero_mem _
  | add z w _ _ hz hw =>
    have h0 : (fun i => afsplitIE v ((z + w) i)) =
        (fun i => afsplitIE v (z i)) + (fun i => afsplitIE v (w i)) := by
      funext i
      simp
    rw [h0]
    exact Submodule.add_mem _ hz hw
  | smul c z _ hz =>
    have h0 : (fun i => afsplitIE v ((c • z) i)) =
        (⟨afsplitIE v c, afsplitIE_mem_OAd' v c.2⟩ : OAd F E) • (fun i => afsplitIE v (z i)) := by
      funext i
      show afsplitIE v ((c : E ⊗[F] v.adicCompletion F) * z i) = afsplitIE v c * afsplitIE v (z i)
      exact map_mul _ _ _
    rw [h0]
    exact Submodule.smul_mem _ _ hz
end GlobalTheory.St.G.InkLoc
