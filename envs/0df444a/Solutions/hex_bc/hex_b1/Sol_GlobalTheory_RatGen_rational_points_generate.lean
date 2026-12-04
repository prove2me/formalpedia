-- Prove2me | solution 1 for GlobalTheory.RatGen.rational_points_generate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T20:40:39.631475+00:00
-- url     : https://prove2.me/submissions/e3f2696b-3a2e-456a-8bcc-efbf82c8c6f6

import Mathlib
import Definitions.hex_30.hex_4a.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksDefs
import Definitions.hex_96.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemClosureUnitary
import Definitions.hex_75.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBoundUnitary
import Definitions.hex_a2.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_RealAdelesCmFieldEquivComplexCmType
import Definitions.hex_02.hex_56.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicUnitaryEqRealMulFiniteSplit
import Definitions.hex_1b.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalPointsGenerate
import Theorems.hex_90.hex_9e.Thm_GlobalTheory_RatGen_closure_preimage_eq_top
import Theorems.hex_b6.hex_fa.Thm_GlobalTheory_RatGen_preconnected_inf
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_9b.hex_c8.Thm_Formalism_L2_Col_CoefPk_finrank_pos
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_70.hex_62.Thm_GlobalTheory_Mass_IsFinProj_continuous
import Theorems.hex_e8.hex_4f.Thm_GlobalTheory_Mem_VolSplit_exists_adelic_split
import Theorems.hex_01.hex_ea.Thm_GlobalTheory_RealApprox_weak_approx_real
import Theorems.hex_5a.hex_a6.Thm_GlobalTheory_UnitarySplit_real_finite_split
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
noncomputable section
open GlobalTheory GlobalTheory.RatGen
open scoped TensorProduct Matrix ComplexOrder
open NumberField Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.RatGen
theorem _root_.solution : ∀ (D : D7) (V : HSp D) (c : CoefA V), V.IsPosDef → V.SigOK → c.Is → Subgroup.closure {γ : GQ V | LinearMap.trace ℂ c.W (c.ρ γ) ≠ 0} = ⊤ ∧ (∀ U : Submodule ℂ c.W, (∀ γ : GQ V, U.map (c.ρ γ) ≤ U) → U = ⊥ ∨ U = ⊤) ∧ ∀ u ∈ GinfC V, ∀ N ∈ nhds u, ∃ γ ∈ GQ V, ∃ k ∈ GfC V, γ * k ∈ N ∧ γ * k ∈ GinfC V := by
  intro D V c hp hs ⟨hfin, _, hcont, hnt, hirr⟩
  have h3 : ∀ u ∈ GinfC V, ∀ N ∈ nhds u, ∃ γ ∈ GQ V, ∃ k ∈ GfC V, γ * k ∈ N ∧ γ * k ∈ GinfC V := by
    intro u hu N hN
    obtain ⟨U, hUN, hU, huU⟩ := mem_nhds_iff.1 hN
    obtain ⟨γ, hγ, k, hk, h1, h2⟩ := GlobalTheory.RealApprox.weak_approx_real V u hu U hU huU
    exact ⟨γ, hγ, k, hk, hUN h1, h2⟩
  refine ⟨?_, fun U hU => hirr U fun h => ?_, h3⟩
  · haveI := preconnected_inf V hp hs
    haveI : IsTopologicalRing (Ainf D.host.F ⊗[D.host.F] D.host.E) :=
      IsModuleTopology.isTopologicalRing (Ainf D.host.F) _
    haveI : IsTopologicalGroup (HA (Ainf D.host.F) D.sp.cm.sig V.gram) :=
      inferInstanceAs (IsTopologicalGroup (HR (Ainf D.host.F) D.sp.cm.sig V.gram))
    obtain ⟨e, he⟩ := GlobalTheory.Mem.VolSplit.exists_adelic_split D.host.F D.host.E D.sp.cm.sig V.rank V.gram
    have hGi : ∀ h : GA D V, (e h).2 = 1 → h ∈ GinfC V := fun h H =>
      MonoidHom.mem_ker.2 (Units.ext ((he h).1.symm.trans (by rw [H]; rfl)))
    have hGf : ∀ h : GA D V, h ∈ GfC V ↔ (e h).1 = 1 := fun h =>
      ⟨fun H => Subtype.ext (Units.ext ((he h).2.trans (congrArg Units.val (MonoidHom.mem_ker.1 H)))),
        fun H => MonoidHom.mem_ker.2 (Units.ext ((he h).2.symm.trans (by rw [H]; rfl)))⟩
    let φ : GQ V →* HA (Ainf D.host.F) D.sp.cm.sig V.gram :=
      (MonoidHom.fst _ _).comp (e.toMulEquiv.toMonoidHom.comp (GQ V).subtype)
    have hφ : ∀ γ : GQ V, φ γ = (e γ.1).1 := fun _ => rfl
    have hd : DenseRange φ := by
      refine dense_iff_inter_open.2 ?_
      rintro O hO ⟨x, hx⟩
      obtain ⟨γ, hγ, k, hk, h1, -⟩ := h3 (e.symm (x, 1)) (hGi _ (by rw [e.apply_symm_apply])) {g | (e g).1 ∈ O}
        ((hO.preimage (continuous_fst.comp e.continuous)).mem_nhds (by
          change (e (e.symm (x, 1))).1 ∈ O
          rwa [e.apply_symm_apply]))
      refine ⟨_, ?_, ⟨γ, hγ⟩, rfl⟩
      rwa [Set.mem_setOf_eq, map_mul, Prod.fst_mul, (hGf k).1 hk, mul_one] at h1
    have htr : Continuous fun h : GA D V => LinearMap.trace ℂ c.W (c.ρ h) := by
      let b := Module.finBasis ℂ c.W
      simp only [LinearMap.trace_eq_matrix_trace ℂ b, Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply]
      exact continuous_finset_sum _ fun i _ => (b.coord i).continuous_of_finiteDimensional.comp (hcont (b i))
    have hc : Continuous fun x : HA (Ainf D.host.F) D.sp.cm.sig V.gram => e.symm (x, 1) :=
      e.symm.continuous.comp (continuous_id.prodMk continuous_const)
    have key := closure_preimage_eq_top φ hd {x | LinearMap.trace ℂ c.W (c.ρ (e.symm (x, 1))) ≠ 0}
      (isOpen_ne_fun (htr.comp hc) continuous_const) (by
        change LinearMap.trace ℂ c.W (c.ρ (e.symm 1)) ≠ 0
        rw [map_one, map_one, LinearMap.trace_one]
        exact_mod_cast (Module.finrank_pos (R := ℂ) (M := c.W)).ne')
    rw [← key]
    congr 1
    ext γ
    have e1 : c.ρ γ = c.ρ (e.symm (φ γ, 1)) := by
      have hk : (γ : GA D V)⁻¹ * e.symm (φ γ, 1) ∈ GfC V := (hGf _).2 (by
        rw [map_mul, map_inv, e.apply_symm_apply, Prod.fst_mul, Prod.fst_inv, hφ, inv_mul_cancel])
      rw [← mul_inv_cancel_left (γ : GA D V) (e.symm (φ γ, 1)), map_mul, hfin _ hk, mul_one]
    rw [Set.mem_setOf_eq, e1]
    rfl
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨a, ha, k, hk, rfl⟩ := (GlobalTheory.UnitarySplit.real_finite_split D V).1 h
    rw [map_mul, hfin k hk, mul_one]
    by_contra hn
    obtain ⟨γ, hγ, k', hk', h1, -⟩ := h3 a ha {g | c.ρ g x ∉ U}
      ((U.closed_of_finiteDimensional.isOpen_compl.preimage (hcont x)).mem_nhds hn)
    rw [Set.mem_setOf_eq, map_mul, hfin k' hk', mul_one] at h1
    exact h1 (hU ⟨γ, hγ⟩ ⟨x, hx, rfl⟩)
end GlobalTheory.RatGen
