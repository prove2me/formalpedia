-- Prove2me | solution 1 for GlobalTheory.CoverHalf.coverHalf_spec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T20:18:02.511865+00:00
-- url     : https://prove2.me/submissions/dfd771c2-aad5-42c8-9d2a-b4fa8b2707e6

import Mathlib
import Definitions.hex_5b.hex_c9.Def_Formalism_LocalToGlobal_IndefiniteReal_OneMapT
import Definitions.hex_d3.hex_51.Def_Formalism_LocalToGlobal_ProjectiveLattices_LevelPb
import Definitions.hex_15.hex_2e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GSplit
import Definitions.hex_be.hex_68.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsHalfOfBasePins
import Theorems.hex_32.hex_7c.Thm_GlobalTheory_CoverHalf_splitOK_of_place
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_94.hex_8f.Thm_Formalism_IndefR_FWT_IsModelBaseFrameFamily_mul
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_05.hex_47.Thm_Formalism_L2_Host_HChar_IsUnitary_mul
import Theorems.hex_2a.hex_12.Thm_Formalism_L2_Host_HChar_LevelLe_mul
import Theorems.hex_b4.hex_c8.Thm_Formalism_L2_Host_HChar_ResEta_mul
import Theorems.hex_a8.hex_18.Thm_Formalism_L2_Host_HChar_TrivOn_mul
import Theorems.hex_e3.hex_0d.Thm_Formalism_L2_Host_HChar_UnrAt_mul
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_5c.hex_03.Thm_Formalism_L2_Pj_LPb_QE_cop_ne
import Theorems.hex_81.hex_40.Thm_Formalism_L2_Pj_LPb_QE_cop_self
import Theorems.hex_58.hex_af.Thm_Formalism_L2_Pj_LPb_QE_map_bar
import Theorems.hex_ee.hex_62.Thm_Formalism_L2_Pj_LPb_QE_mul
import Theorems.hex_a6.hex_d7.Thm_Formalism_L2_Pj_LPb_map_JK
import Theorems.hex_9c.hex_a6.Thm_Formalism_L2_Pj_LPb_pb_eq_JK
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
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
noncomputable section
open NumberField IsDedekindDomain UniqueFactorizationMonoid
open Formalism.BasicNotions Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.FWT Formalism.L2.Pj Formalism.L2.Pj.LPb ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped Pointwise
open GlobalTheory GlobalTheory.CoverHalf
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace GlobalTheory.CoverHalf
theorem _root_.solution {Q : Finset (Pl D.host.E)} (hQ : IsTwistPlaces D.host.g Q)
    (h2 : ∀ PP ∈ Q, (2 : 𝓞 D.host.E) ∉ PP.asIdeal)
    (h1 : ∀ PP ∈ Q, ∀ PP' ∈ Q, (∃ p : ℕ, p.Prime ∧ (p : 𝓞 D.host.E) ∈ PP.asIdeal ∧ (p : 𝓞 D.host.E) ∈ PP'.asIdeal) →
      PP.asIdeal.comap (algebraMap (𝓞 D.host.K) (𝓞 D.host.E)) = PP'.asIdeal.comap (algebraMap (𝓞 D.host.K) (𝓞 D.host.E))) :
    ∃ pd : ℕ, Odd pd ∧ Nat.Coprime pd (D.host.g 0 * D.host.g 1) ∧
      (∃ G : Set (𝓞 D.host.E), coverHalf D Q = Ideal.span G ∧ G ⊆ Algebra.adjoin ℤ {w0E D}) ∧
      coverHalf D Q * (coverHalf D Q).map (bH D) = Ideal.span {(pd : 𝓞 D.host.E)} ∧
      coverHalf D Q ⊔ (coverHalf D Q).map (bH D) = ⊤ := by
  classical
  set S := Q.image (fun PP => PP.under (𝓞 D.host.K)) with hS
  have key : ∀ 𝔭 : HeightOneSpectrum (𝓞 D.host.K), ∃ (q : ℕ) (e : ℤ), 𝔭 ∈ S → SplitOK D q ∧ (∀ i, q ≠ D.host.g i) ∧
      (q : 𝓞 D.host.K) ∈ 𝔭.asIdeal ∧
      (q : ℤ) ∣ e ^ 2 - e + mE D ∧ IsCoprime (1 - 2 * e) (q : ℤ) ∧ 𝔭.asIdeal = JK D q e := by
    intro 𝔭
    by_cases h : 𝔭 ∈ S
    · obtain ⟨PP, hPP, rfl⟩ := Finset.mem_image.1 h
      obtain ⟨⟨q, hq, hc, hu, hg⟩, -⟩ := hQ PP hPP
      obtain ⟨hm, hs⟩ := splitOK_of_place PP hq hc hu (h2 PP hPP)
      have hm' : (q : 𝓞 D.host.K) ∈ (PP.under (𝓞 D.host.K)).asIdeal := by
        show algebraMap (𝓞 D.host.K) (𝓞 D.host.E) q ∈ PP.asIdeal
        rwa [map_natCast]
      obtain ⟨e, he⟩ := pb_eq_JK D hs _ hm'
      exact ⟨q, e, fun _ => ⟨hs, hg, hm', he⟩⟩
    · exact ⟨0, 0, fun h' => absurd h' h⟩
  choose q e hqe using key
  have hinj : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → q a ≠ q b := by
    intro a ha b hb hab h
    have ha' := (hqe a ha).2.2.1
    have hb' := (hqe b hb).2.2.1
    have hp := (hqe a ha).1.1
    rw [← h] at hb'
    obtain ⟨PP, hPP, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨PP', hPP', rfl⟩ := Finset.mem_image.1 hb
    refine hab (HeightOneSpectrum.ext (h1 PP hPP PP' hPP' ⟨_, hp, ?_, ?_⟩))
    · rw [← map_natCast (algebraMap (𝓞 D.host.K) (𝓞 D.host.E))]; exact ha'
    · rw [← map_natCast (algebraMap (𝓞 D.host.K) (𝓞 D.host.E))]; exact hb'
  have hI : coverHalf D Q = ∏ a ∈ S, QE D (q a) (e a) := by
    unfold coverHalf
    refine Finset.prod_congr (by convert rfl) fun a ha => ?_
    rw [(hqe a ha).2.2.2.2.2, map_JK]
  have hIb : (coverHalf D Q).map (bH D) = ∏ a ∈ S, QE D (q a) (1 - e a) := by
    rw [hI, ← Ideal.mapHom_apply, map_prod]
    exact Finset.prod_congr rfl fun a _ => QE_map_bar D _ _
  refine ⟨∏ a ∈ S, q a, ?_, ?_, ?_, ?_, ?_⟩
  · exact Finset.prod_induction _ Odd (fun _ _ => Odd.mul) odd_one
      fun a ha => (hqe a ha).1.1.odd_of_ne_two (hqe a ha).1.2.1
  · refine Nat.Coprime.prod_left fun a ha => Nat.Coprime.mul_right ?_ ?_
    · exact (Nat.coprime_primes (hqe a ha).1.1 (D.host.g_prime 0)).2 ((hqe a ha).2.1 0)
    · exact (Nat.coprime_primes (hqe a ha).1.1 (D.host.g_prime 1)).2 ((hqe a ha).2.1 1)
  · rw [hI]
    refine Finset.prod_induction _
      (fun J => ∃ G : Set (𝓞 D.host.E), J = Ideal.span G ∧ G ⊆ Algebra.adjoin ℤ {w0E D}) ?_ ?_ ?_
    · rintro _ _ ⟨G, rfl, hG⟩ ⟨G', rfl, hG'⟩
      refine ⟨G * G', Ideal.span_mul_span' _ _, fun x hx => ?_⟩
      obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_mul.1 hx
      exact Subalgebra.mul_mem _ (hG ha) (hG' hb)
    · exact ⟨{1}, by simp, fun x hx => by rw [Set.mem_singleton_iff.1 hx]; exact Subalgebra.one_mem _⟩
    · intro a _
      refine ⟨_, rfl, fun y hy => ?_⟩
      rcases hy with rfl | hy
      · exact Subalgebra.natCast_mem _ _
      · rw [Set.mem_singleton_iff.1 hy]
        exact Subalgebra.sub_mem _ (Algebra.subset_adjoin (Set.mem_singleton _)) (Subalgebra.intCast_mem _ _)
  · rw [hIb, hI, ← Finset.prod_mul_distrib, Nat.cast_prod, ← Ideal.prod_span_singleton]
    exact Finset.prod_congr rfl fun a ha => QE_mul D _ _ (hqe a ha).2.2.2.1 (hqe a ha).2.2.2.2.1
  · rw [hIb, hI, ← Ideal.isCoprime_iff_sup_eq]
    refine IsCoprime.prod_left fun a ha => IsCoprime.prod_right fun b hb => ?_
    by_cases hab : a = b
    · subst hab
      exact QE_cop_self D _ _ (hqe a ha).2.2.2.2.1
    · exact QE_cop_ne D (hqe a ha).1.1 (hqe b hb).1.1 (hinj a ha b hb hab) _ _
end GlobalTheory.CoverHalf
