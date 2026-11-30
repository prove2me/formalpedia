-- Prove2me | solution 1 for GlobalTheory.LatAdelicBasis.exists_glued
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T05:24:54.942284+00:00
-- url     : https://prove2.me/submissions/b3de2aa5-35d9-4095-89aa-0f31521e9905

import Mathlib
import Definitions.hex_28.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FactorResIEqResS
import Definitions.hex_f2.hex_09.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CompletedLatticeEqAdelicCompletionAndGram
import Definitions.hex_c8.hex_85.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_IsPrincipalIdealRingLoc
import Definitions.hex_a3.hex_07.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsRootNear
import Definitions.hex_5d.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NatMulIntegral
import Definitions.hex_61.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLatticeBasisHermitianSpace
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_8b.hex_7e.Thm_GlobalTheory_FormTies_ProductsShort_mem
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
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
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



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LatAdelicBasis
open NumberField IsDedekindDomain
open scoped TensorProduct Matrix
namespace GlobalTheory.LatAdelicBasis
theorem _root_.solution {O E R : Type} [CommRing O] [Field E] [Algebra O E] [CommRing R] (φ : E →+* R) (S : Subring R)
    (hO : ∀ o : O, φ (algebraMap O E o) ∈ S) {n : ℕ} (L : Submodule O (Fin n → E)) (N k : ℕ) (γ : GL (Fin n) E)
    (h1 : ∀ j, (N : E) • (Pi.single j 1 : Fin n → E) ∈ L)
    (h2 : ∀ x ∈ L, ∀ i, ∃ o : O, (N : E) * x i = algebraMap O E o)
    (h3 : ∀ j, (fun i => γ.val i j) ∈ L)
    (h4 : ∀ x ∈ L, ∀ i, ∃ o : O, (k : E) * ((γ⁻¹).val *ᵥ x) i = algebraMap O E o)
    (e f u : R) (he : e ∈ S) (hf : f ∈ S) (hu : u ∈ S) (hee : e * e = e) (hef : 1 - e = N * f)
    (heu : e * k * u = e) :
    ∃ β : GL (Fin n) R, ∀ z : Fin n → R,
      z ∈ Submodule.span S ((fun x : Fin n → E => fun i => φ (x i)) '' (L : Set (Fin n → E))) ↔
        ∀ i, ((β⁻¹).val *ᵥ z) i ∈ S := by
  classical
  have key : ∀ P Q : Matrix (Fin n) (Fin n) R, P * Q = 1 →
      (e • P + (1 - e) • (1 : Matrix (Fin n) (Fin n) R)) * (e • Q + (1 - e) • (1 : Matrix (Fin n) (Fin n) R)) = 1 := by
    intro P Q h
    have a1 : e * (1 - e) = 0 := by rw [mul_sub, hee, mul_one, sub_self]
    have a2 : (1 - e) * e = 0 := by rw [mul_comm, a1]
    have a3 : (1 - e) * (1 - e) = 1 - e := by rw [mul_sub, a2, mul_one, sub_zero]
    simp only [add_mul, mul_add, smul_mul_smul_comm, h, hee, a1, a2, a3, zero_smul, add_zero, zero_add, mul_one]
    rw [← add_smul, add_sub_cancel, one_smul]
  have hPQ : γ.val.map φ * (γ⁻¹).val.map φ = 1 := by
    rw [← Matrix.map_mul, Units.mul_inv, Matrix.map_one _ (map_zero φ) (map_one φ)]
  have hQP : (γ⁻¹).val.map φ * γ.val.map φ = 1 := by
    rw [← Matrix.map_mul, Units.inv_mul, Matrix.map_one _ (map_zero φ) (map_one φ)]
  let β : GL (Fin n) R := ⟨_, _, key _ _ hPQ, key _ _ hQP⟩
  refine ⟨β, fun z => ⟨fun hz => ?_, fun hz => ?_⟩⟩
  · induction hz using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨x, hx, rfl⟩ := hy
      intro i
      obtain ⟨o, ho⟩ := h2 x hx i
      obtain ⟨p, hp⟩ := h4 x hx i
      have hm : ((γ⁻¹).val.map φ *ᵥ fun i => φ (x i)) i = φ (((γ⁻¹).val *ᵥ x) i) :=
        (RingHom.map_mulVec φ _ x i).symm
      have ho' := congrArg φ ho
      have hp' := congrArg φ hp
      rw [map_mul, map_natCast] at ho' hp'
      have : ((β⁻¹).val *ᵥ fun i => φ (x i)) i = e * u * φ (algebraMap O E p) + f * φ (algebraMap O E o) := by
        change ((e • (γ⁻¹).val.map φ + (1 - e) • (1 : Matrix (Fin n) (Fin n) R)) *ᵥ fun i => φ (x i)) i = _
        rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.add_apply,
          Pi.smul_apply, Pi.smul_apply, hm, smul_eq_mul, smul_eq_mul, ← ho', ← hp', hef]
        linear_combination (-φ (((γ⁻¹).val *ᵥ x) i)) * heu
      rw [this]
      exact add_mem (mul_mem (mul_mem he hu) (hO p)) (mul_mem hf (hO o))
    | zero => intro i; rw [Matrix.mulVec_zero]; exact zero_mem _
    | add y w _ _ hy hw => intro i; rw [Matrix.mulVec_add]; exact add_mem (hy i) (hw i)
    | smul a y _ hy =>
      intro i
      rw [Subring.smul_def, Matrix.mulVec_smul]
      exact mul_mem a.2 (hy i)
  · have hz' : z = ∑ j, (⟨_, hz j⟩ : S) • ((⟨e, he⟩ : S) • (fun i => φ (γ.val i j)) +
        (⟨f, hf⟩ : S) • fun i => φ (((N : E) • (Pi.single j 1 : Fin n → E)) i)) := by
      have : z = β.val *ᵥ ((β⁻¹).val *ᵥ z) := by
        rw [Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]
      conv_lhs => rw [this]
      generalize (β⁻¹).val *ᵥ z = w at hz
      funext i
      simp only [Finset.sum_apply, Subring.smul_def, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      change ∑ j, (e • γ.val.map φ + (1 - e) • (1 : Matrix (Fin n) (Fin n) R)) i j * w j = _
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hef]
      by_cases h : i = j <;> simp [h, Matrix.one_apply, Pi.single_apply] <;> ring
    rw [hz']
    refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (add_mem ?_ ?_)
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, h3 j, rfl⟩)
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, h1 j, rfl⟩)
end GlobalTheory.LatAdelicBasis
