-- Prove2me | solution 1 for GlobalTheory.EnvCentre.center_directSum_card
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T08:55:30.454296+00:00
-- url     : https://prove2.me/submissions/c3232111-64d5-4033-aeb4-b8d521b21abd

import Mathlib
import Definitions.hex_b5.hex_5d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__AutomorphicFormsFiniteIdeal_b0faf62f09419ac0
import Definitions.hex_be.hex_77.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HarishChandraFinite_65ac4ed5c44bce9e
import Definitions.hex_20.hex_32.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsSigmaList
import Definitions.hex_19.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CenterTensorProductMemRange
import Definitions.hex_ac.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CenterEnvelopingAlgebraDirectSum
import Theorems.hex_3b.hex_81.Thm_GlobalTheory_EnvCentre_decomp_left
import Theorems.hex_5a.hex_8a.Thm_GlobalTheory_EnvCentre_decomp_right
import Theorems.hex_1b.hex_87.Thm_P2M_GlobalTheory_EnvCentre_algHom_ext___f8dc52a42842
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_9f.hex_81.Thm_GlobalTheory_CenterTensor_center_eq_adjoin
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_d2.hex_36.Thm_GlobalTheory_SmoothForms_center_eq_adjoin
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



set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta MeasureTheory GlobalTheory.AutFinLit GlobalTheory.Published.AutFin
open GlobalTheory.IndefiniteRowSideFullHecke.LieAlgebraExponentialFamilies (LieAt LieInf atPlace IsExpFam IsSmoothInf wordDer)
open scoped TensorProduct DirectSum Classical
open GlobalTheory GlobalTheory.EnvCentre
open UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
namespace GlobalTheory.EnvCentre
theorem _root_.solution (n : ℕ) : ∀ (σ : Type) [Fintype σ] [DecidableEq σ],
    Fintype.card σ = n → ∀ (L : σ → Type) [∀ i, LieRing (L i)] [∀ i, LieAlgebra ℂ (L i)]
    (m : ∀ i, UniversalEnvelopingAlgebra ℂ (L i) →ₐ[ℂ] UniversalEnvelopingAlgebra ℂ (⨁ i, L i)),
    (∀ i x, m i (ι ℂ x) = ι ℂ (DirectSum.of L i x : ⨁ i, L i)) →
    Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ (⨁ i, L i)) = Algebra.adjoin ℂ
      (⋃ i, m i '' (Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ (L i)) : Set _)) := by
  induction n using Nat.strong_induction_on with
  | _ n IH =>
  intro σ _ _ hn L _ _ m hm
  rcases isEmpty_or_nonempty σ with he | ⟨⟨a⟩⟩
  · rw [Set.iUnion_of_empty, Algebra.adjoin_empty]
    refine le_antisymm (fun z _ => ?_) bot_le
    refine mem_of_ι_mem (AlgHom.id ℂ _) ⊥ (fun x => ?_) z
    have hx : x = 0 := DFinsupp.ext fun i => isEmptyElim i
    rw [hx, map_zero, map_zero]
    exact zero_mem _
  · let m' : ∀ k : {i // i ≠ a}, UniversalEnvelopingAlgebra ℂ (L k.1) →ₐ[ℂ]
        UniversalEnvelopingAlgebra ℂ (⨁ k : {i // i ≠ a}, L k.1) := fun k =>
      lift ℂ ((ι ℂ).comp (DirectSum.lieAlgebraOf ℂ {i // i ≠ a} (fun k => L k.1) k))
    have hm' : ∀ k x, m' k (ι ℂ x) =
        ι ℂ (DirectSum.of (fun k : {i // i ≠ a} => L k.1) k x) := fun k x => lift_ι_apply _ _ _
    have hlt : Fintype.card {i // i ≠ a} < n :=
      hn ▸ Fintype.card_subtype_lt (x := a) (fun h => h rfl)
    have IH' := IH _ hlt {i // i ≠ a} rfl (fun k => L k.1) m' hm'
    let J : UniversalEnvelopingAlgebra ℂ (⨁ k : {i // i ≠ a}, L k.1) →ₐ[ℂ]
        UniversalEnvelopingAlgebra ℂ (⨁ i, L i) := lift ℂ ((ι ℂ).comp (inclRest L a))
    have hJ : ∀ k u, J (m' k u) = m k.1 u := fun k u => by
      have : J.comp (m' k) = m k.1 := algHom_ext_ι fun x => by
        rw [AlgHom.comp_apply, hm', hm, lift_ι_apply, LieHom.comp_apply, inclRest_of]
      exact AlgHom.congr_fun this u
    have hE1 : ∀ u, splitOff L a (u ⊗ₜ 1) = m a u := fun u => by
      have : lift ℂ ((ι ℂ).comp (DirectSum.lieAlgebraOf ℂ σ L a)) = m a :=
        algHom_ext_ι fun x => by rw [hm, lift_ι_apply]; rfl
      rw [← this]
      exact decomp_left _ _ _ _ _ _ _ _ _ _ u
    have hE2 : ∀ b, splitOff L a (1 ⊗ₜ b) = J b := fun b =>
      decomp_right _ _ _ _ _ _ _ _ _ _ b
    rw [GlobalTheory.CenterTensor.center_eq_adjoin _ _ _ (splitOff L a)]
    simp only [hE1, hE2]
    refine le_antisymm (Algebra.adjoin_le (Set.union_subset ?_ ?_))
      (Algebra.adjoin_le (Set.iUnion_subset fun i => ?_))
    · rintro _ ⟨u, hu, rfl⟩
      exact Algebra.subset_adjoin (Set.mem_iUnion.2 ⟨a, u, hu, rfl⟩)
    · rintro _ ⟨b, hb, rfl⟩
      rw [IH'] at hb
      refine (Subalgebra.mem_comap _ J b).1 (Algebra.adjoin_le (S := Subalgebra.comap J _) ?_ hb)
      intro y hy
      obtain ⟨k, u, hu, rfl⟩ := Set.mem_iUnion.1 hy
      exact Algebra.subset_adjoin (Set.mem_iUnion.2 ⟨k.1, u, hu, (hJ k u).symm⟩)
    · rintro _ ⟨u, hu, rfl⟩
      by_cases h : i = a
      · subst h
        exact Algebra.subset_adjoin (Or.inl ⟨u, hu, rfl⟩)
      · refine Algebra.subset_adjoin (Or.inr ⟨m' ⟨i, h⟩ u, ?_, hJ ⟨i, h⟩ u⟩)
        rw [IH']
        exact Algebra.subset_adjoin (Set.mem_iUnion.2 ⟨⟨i, h⟩, u, hu, rfl⟩)
end GlobalTheory.EnvCentre
