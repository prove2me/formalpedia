-- Prove2me | solution 1 for Formalism.L2.SG.Pf.LocalDenominators.baseChangeAt_mem_localLattice_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T01:26:31.030257+00:00
-- url     : https://prove2.me/submissions/9679679b-143b-45e4-82b1-555b72d415f3

import Mathlib
import Definitions.hex_89.hex_de.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocalDenominators
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_b8.hex_93.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_ExistsBasisLocF
import Definitions.hex_4e.hex_b6.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleLayerExistsGenerators
import Definitions.hex_42.hex_33.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_EmbeddingIntegerAlgebraMap
import Theorems.hex_a8.hex_d9.Thm_Formalism_L2_SG_Pf_LocalDenominators_iE_mem_O_iff_D
import Theorems.hex_25.hex_45.Thm_P2M_Formalism_L2_SG_Pf_LocalDenominators_baseChange_smul__61787e781e93
import Theorems.hex_3b.hex_36.Thm_Formalism_L2_SG_Pf_LocalDenominators_chat_bcP
import Theorems.hex_94.hex_b5.Thm_Formalism_L2_SG_Pf_LocalDenominators_chat_add
import Theorems.hex_6b.hex_e7.Thm_Formalism_L2_SG_Pf_LocalDenominators_chat_smul
import Theorems.hex_e1.hex_5f.Thm_Formalism_L2_SG_Pf_LocalDenominators_chat_zero
import Theorems.hex_f7.hex_47.Thm_Formalism_L2_SG_Pf_LocalDenominators_iE_t_inv_mem
import Theorems.hex_6f.hex_c2.Thm_Formalism_L2_SG_Pf_LocalDenominators_iF_t_ne
import Theorems.hex_b8.hex_6e.Thm_Formalism_L2_SG_Pf_LocalDenominators_oE_smul
import Theorems.hex_97.hex_a7.Thm_Formalism_L2_SG_Pf_LocalDenominators_oF_coe
import Theorems.hex_3a.hex_e4.Thm_Formalism_L2_SG_Pf_LocalDenominators_hO
import Theorems.hex_14.hex_63.Thm_Formalism_L2_SG_Pf_LocalDenominators_smul_mem_localLattice
import Theorems.hex_86.hex_b3.Thm_Formalism_L2_SG_Pf_LocalDenominators_coord_int
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_d4.hex_08.Thm_Formalism_HermitianLattices_Ext_L3_Cell_InI_zero
import Theorems.hex_b9.hex_83.Thm_Formalism_HermitianLattices_Ext_L3_FiniteUnitaryColumns_emb_succ_succ
import Theorems.hex_22.hex_a2.Thm_Formalism_HermitianLattices_Ext_L3_FiniteUnitaryColumns_emb_succ_zero
import Theorems.hex_be.hex_24.Thm_Formalism_HermitianLattices_Ext_L3_FiniteUnitaryColumns_emb_zero_succ
import Theorems.hex_92.hex_dd.Thm_Formalism_HermitianLattices_Ext_L3_FiniteUnitaryColumns_emb_zero_zero
import Theorems.hex_92.hex_aa.Thm_Formalism_HermitianLattices_Ext_L3_HU_Ent_add
import Theorems.hex_92.hex_79.Thm_Formalism_HermitianLattices_Ext_L3_HU_Ent_mul
import Theorems.hex_e5.hex_0d.Thm_Formalism_HermitianLattices_Ext_L3_HU_Ent_smul
import Theorems.hex_ee.hex_4d.Thm_Formalism_HermitianLattices_Ext_L3_HU_Ent_zero
import Theorems.hex_79.hex_4a.Thm_Formalism_HermitianLattices_Ext_L3_HU_InP_zero
import Theorems.hex_e5.hex_18.Thm_Formalism_HermitianLattices_Ext_L3_LocalSpans_exists_basis_locF
import Theorems.hex_36.hex_3a.Thm_Formalism_HermitianLattices_Ext_L3_LocalSpans_mem_locF
import Theorems.hex_8c.hex_3d.Thm_Formalism_HermitianLattices_Ext_L3_U0_Dv_add
import Theorems.hex_e7.hex_77.Thm_Formalism_HermitianLattices_Ext_L3_U0_Dv_mem
import Theorems.hex_14.hex_47.Thm_Formalism_HermitianLattices_Ext_L3_WCA_InI_add
import Theorems.hex_79.hex_64.Thm_Formalism_HermitianLattices_Ext_L3_WCA_InI_mul
import Theorems.hex_ef.hex_d5.Thm_Formalism_HermitianLattices_Ext_L3_WCA_InL_add
import Theorems.hex_37.hex_ff.Thm_Formalism_HermitianLattices_Ext_L3_WCA_InL_mem
import Theorems.hex_46.hex_b0.Thm_Formalism_HermitianLattices_Ext_L3_WCA_InL_smul
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_59.hex_3c.Thm_Formalism_L2_SG_Pf_LocalDenominators_iE_alg
import Theorems.hex_c7.hex_89.Thm_Formalism_L2_SG_Pf_LocalDenominators_iE_int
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
attribute [local simp] Formalism.HermitianLattices.Ext.L3.FiniteUnitaryColumns.emb_succ_succ
attribute [local simp] Formalism.HermitianLattices.Ext.L3.FiniteUnitaryColumns.emb_succ_zero
attribute [local simp] Formalism.HermitianLattices.Ext.L3.FiniteUnitaryColumns.emb_zero_succ
attribute [local simp] Formalism.HermitianLattices.Ext.L3.FiniteUnitaryColumns.emb_zero_zero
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
open scoped Classical
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermLoc
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.LocalDenominators
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable (Zd : LocDat D) (p : PlF D)
namespace Formalism.L2.SG.Pf.LocalDenominators
theorem _root_.solution {Λ : Submodule (𝓞 D.host.E) (VS D).V} (hΛ : Submodule.IsLattice D.host.E Λ) (x : (VS D).V) :
    baseChange₂ D p x ∈ lattice₂ D Zd.M p Λ ↔ x ∈ Formalism.HermitianLattices.Ext.L3.locF p.asIdeal Λ := by
  haveI := p.isPrime
  constructor
  · intro hx
    obtain ⟨b, hbΛ, hbloc⟩ := Formalism.HermitianLattices.Ext.L3.LocalSpans.exists_basis_locF hΛ p.isMaximal
    have key : ∀ i, (D.s.atP p).ιE (b.coord i x) ∈ (D.s.atP p).O := by
      intro i
      have hcall : ∀ v ∈ lattice₂ D Zd.M p Λ, chat p (b.coord i) v ∈ (D.s.atP p).O := by
        intro v hv
        induction hv using Submodule.span_induction with
        | mem v hv =>
          obtain ⟨y, hy, rfl⟩ := hv
          rw [chat_bcP]
          have hy' : y ∈ Formalism.HermitianLattices.Ext.L3.locF p.asIdeal (Submodule.span (𝓞 D.host.E) (Set.range b)) := by
            rw [hbloc]; exact (Formalism.HermitianLattices.Ext.L3.LocalSpans.mem_locF p.asIdeal Λ y).2 ⟨1, fun h => p.isPrime.ne_top
              ((Ideal.eq_top_iff_one _).2 h), by simpa using hy⟩
          obtain ⟨t, ht, hty⟩ := (Formalism.HermitianLattices.Ext.L3.LocalSpans.mem_locF p.asIdeal _ y).1 hy'
          have hint := coord_int i hty
          rw [oE_smul, oF_coe, map_smul, smul_eq_mul] at hint
          have h1 := iE_int (D.s.atP p) hint
          rw [map_mul, iE_alg] at h1
          have e : (D.s.atP p).ιE (b.coord i y) =
              algebraMap (D.s.atP p).Fp (D.s.atP p).Ep ((D.s.atP p).ιF (t : D.host.F))⁻¹ *
              (algebraMap (D.s.atP p).Fp (D.s.atP p).Ep ((D.s.atP p).ιF (t : D.host.F)) * (D.s.atP p).ιE (b.coord i y)) := by
            rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ (iF_t_ne p ht), map_one, one_mul]
          rw [e]
          exact (D.s.atP p).O.mul_mem (iE_t_inv_mem p ht) h1
        | zero => rw [chat_zero]; exact (D.s.atP p).O.zero_mem
        | add a c _ _ ha hc => rw [chat_add]; exact (D.s.atP p).O.add_mem ha hc
        | smul a v _ hv =>
          have ha : (a : (D.s.atP p).Ep) ∈ (D.s.atP p).O := by rw [← hO Zd p]; exact a.2
          have e : a • v = (a : (D.s.atP p).Ep) • v := rfl
          rw [e, chat_smul]
          exact (D.s.atP p).O.mul_mem ha hv
      have hc := hcall _ hx
      rwa [chat_bcP] at hc
    have hint : ∀ i, ∃ s : 𝓞 D.host.F, s ∉ p.asIdeal ∧
        IsIntegral ℤ (algebraMap D.host.F D.host.E (s : D.host.F) * b.coord i x) := fun i =>
      (iE_mem_O_iff_D p _).1 (key i)
    choose s hs hsi using hint
    set t : 𝓞 D.host.F := ∏ i, s i with htdef
    have ht : t ∉ p.asIdeal := by
      rw [htdef]
      intro h
      obtain ⟨i, -, hi⟩ := Ideal.IsPrime.prod_mem_iff.1 h
      exact hs i hi
    have hsF : ∀ j, IsIntegral ℤ (algebraMap D.host.F D.host.E (s j : D.host.F)) := fun j => by
      have := (s j).2
      exact (show IsIntegral ℤ ((s j : D.host.F)) from (s j).2).map (algebraMap D.host.F D.host.E).toIntAlgHom
    have hT : ∀ i, IsIntegral ℤ (algebraMap D.host.F D.host.E (t : D.host.F) * b.coord i x) := by
      intro i
      have e : algebraMap D.host.F D.host.E (t : D.host.F) =
          (∏ j ∈ Finset.univ.erase i, algebraMap D.host.F D.host.E (s j : D.host.F)) *
            algebraMap D.host.F D.host.E (s i : D.host.F) := by
        show algebraMap D.host.F D.host.E (algebraMap (𝓞 D.host.F) D.host.F t) = _
        rw [htdef, map_prod, map_prod, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
      rw [e, mul_assoc]
      refine IsIntegral.mul ?_ (hsi i)
      exact Finset.prod_induction _ (fun z => IsIntegral ℤ z) (fun a c ha hc => ha.mul hc) isIntegral_one
        (fun j _ => hsF j)
    have hx' : x ∈ Formalism.HermitianLattices.Ext.L3.locF p.asIdeal (Submodule.span (𝓞 D.host.E) (Set.range b)) := by
      refine (Formalism.HermitianLattices.Ext.L3.LocalSpans.mem_locF p.asIdeal _ x).2 ⟨t, ht, ?_⟩
      rw [oE_smul, oF_coe]
      have ex : x = ∑ i, b.repr x i • b i := (b.sum_repr x).symm
      rw [ex, Finset.smul_sum]
      refine Submodule.sum_mem _ fun i _ => ?_
      rw [smul_smul]
      have hTi : IsIntegral ℤ (algebraMap D.host.F D.host.E (t : D.host.F) * b.repr x i) := hT i
      have hmem := Submodule.smul_mem (Submodule.span (𝓞 D.host.E) (Set.range b)) (⟨_, hTi⟩ : 𝓞 D.host.E)
        (Submodule.subset_span ⟨i, rfl⟩ : b i ∈ Submodule.span (𝓞 D.host.E) (Set.range b))
      convert hmem using 1
      exact (oE_smul (⟨_, hTi⟩ : 𝓞 D.host.E) (b i)).symm
    rwa [hbloc] at hx'
  · intro hx
    obtain ⟨t, ht, htx⟩ := (Formalism.HermitianLattices.Ext.L3.LocalSpans.mem_locF p.asIdeal Λ x).1 hx
    have h1 : baseChange₂ D p (algebraMap (𝓞 D.host.F) (𝓞 D.host.E) t • x) ∈ lattice₂ D Zd.M p Λ :=
      Submodule.subset_span ⟨_, htx, rfl⟩
    rw [oE_smul, oF_coe, baseChange_smul₂, iE_alg] at h1
    have e : baseChange₂ D p x = algebraMap (D.s.atP p).Fp (D.s.atP p).Ep ((D.s.atP p).ιF (t : D.host.F))⁻¹ •
        (algebraMap (D.s.atP p).Fp (D.s.atP p).Ep ((D.s.atP p).ιF (t : D.host.F)) • baseChange₂ D p x) := by
      rw [smul_smul, ← map_mul, inv_mul_cancel₀ (iF_t_ne p ht), map_one, one_smul]
    rw [e]
    exact smul_mem_localLattice Zd p (iE_t_inv_mem p ht) h1
end Formalism.L2.SG.Pf.LocalDenominators
