-- Prove2me | solution 1 for GlobalTheory.KAvgFinite.finiteDimensional_iSup_range
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T22:27:55.070476+00:00
-- url     : https://prove2.me/submissions/26308e17-07d9-4ce0-8fab-fc7e813ae9d7

import Mathlib
import Definitions.hex_91.hex_9c.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_PseudoCoefficientUpqTrivial
import Definitions.hex_a2.hex_70.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_DiscreteSeriesCharacter
import Definitions.hex_59.hex_d8.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleCoefficientsAnalytic
import Definitions.hex_40.hex_8f.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsAdmOnOfFiniteDimensional
import Definitions.hex_16.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_IrreducibleUnitaryAdmissible
import Definitions.hex_e1.hex_c1.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_PseudoCoefficientExistence
import Definitions.hex_da.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MatrixConclIffOfIsDS
import Definitions.hex_fa.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AdmissibleUnitaryKFinite
import Definitions.hex_ae.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsCompactFiniteApproxIdentity
import Definitions.hex_9f.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_KFiniteApproximateIdentity
import Definitions.hex_63.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormDwLeSobNorm
import Definitions.hex_df.hex_77.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsKProjectorFiniteDim
import Theorems.hex_80.hex_82.Thm_GlobalTheory_KAvgFinite_starProjection_comm
import Theorems.hex_9f.hex_9b.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_zero
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_3c.hex_76.Thm_GlobalTheory_AdelicU_embOverOf_val
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_b0.hex_b7.Thm_GlobalTheory_AdelicU_restrictedEquiv_apply
import Theorems.hex_45.hex_84.Thm_GlobalTheory_GKModule_mem_kFinVec
import Theorems.hex_9c.hex_34.Thm_GlobalTheory_GKModule_starProjection_comm
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_d7.hex_9e.Thm_GlobalTheory_IndefiniteRowSideFullHecke_InvariantRadonFibre_fibreIntegral_mk
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_7b.hex_f0.Thm_GlobalTheory_RestrMeas_normHaar_self
import Theorems.hex_63.hex_32.Thm_GlobalTheory_SchurProjCompare_IsCyclic_ext
import Theorems.hex_9e.hex_06.Thm_GlobalTheory_SmoothGlob_stdOp_apply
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
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict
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
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.AdelicU.embOverOf_val
attribute [local simp] GlobalTheory.AdelicU.heightGL_one
attribute [local simp] GlobalTheory.AdelicU.height_one
attribute [local simp] GlobalTheory.AdelicU.infEmb_tmul
attribute [local simp] GlobalTheory.AdelicU.restrictedEquiv_apply
attribute [local simp] GlobalTheory.GKModule.mem_kFinVec
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.IndefiniteRowSideFullHecke.InvariantRadonFibre.fibreIntegral_mk
attribute [local simp] GlobalTheory.LocalLattice.hermPairing_apply
attribute [local simp] GlobalTheory.RestrMeas.normHaar_self
attribute [local simp] GlobalTheory.SmoothGlob.stdOp_apply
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
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero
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
open MeasureTheory Matrix Filter Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.FlagMeas GlobalTheory.GKModule GlobalTheory.RealInd GlobalTheory.OpTrace
open GlobalTheory.SmoothGlob (lieSet)
open GlobalTheory.Dec (IsHaarSub HasInfChar IsSqIntIrr)
open GlobalTheory.Orb (ujMat ujRep CcMat IsBiFinite IsUnitEquiv IsCharFn IsRegSS cent HasOrbInt quotMeas)
open GlobalTheory.AutomorphicL2Unitary (IsTopIrreducible)
open GlobalTheory.HCChar GlobalTheory.Published GlobalTheory.Published.Langlands
open scoped InnerProductSpace Topology ENNReal ComplexConjugate
noncomputable section
open GlobalTheory GlobalTheory.KAvgFinite
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {Kt : Type}
namespace GlobalTheory.KAvgFinite
theorem _root_.solution {s : Kt → (H →L[ℂ] H)} (hs : ∀ k v, ‖s k v‖ = ‖v‖) (hA : FinMult s) :
    ∀ (d : ℕ) (E : Type) [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E], Module.finrank ℂ E ≤ d →
    ∀ (ρ : Kt → Module.End ℂ E) (ι : Type) (T : ι → E →ₗ[ℂ] H), (∀ i k x, T i (ρ k x) = s k (T i x)) →
    FiniteDimensional ℂ (⨆ i, LinearMap.range (T i) : Submodule ℂ H) := by
  intro d
  induction d with
  | zero =>
    intro E _ _ _ hd ρ ι T hT
    have hsub : Subsingleton E := (Module.finrank_zero_iff (R := ℂ) (M := E)).1 (by omega)
    have : (⨆ i, LinearMap.range (T i)) = ⊥ := by
      refine iSup_eq_bot.2 fun i => ?_
      rw [LinearMap.range_eq_bot]
      ext x
      rw [Subsingleton.elim x 0]
      simp
    rw [this]
    infer_instance
  | succ d ih =>
    intro E _ _ _ hd ρ ι T hT
    by_cases hirr : ∀ E' : Submodule ℂ E, (∀ k, ∀ x ∈ E', ρ k x ∈ E') → E' = ⊥ ∨ E' = ⊤
    · by_cases h0 : ∀ i, T i = 0
      · have : (⨆ i, LinearMap.range (T i)) = ⊥ := by
          refine iSup_eq_bot.2 fun i => ?_
          rw [h0 i, LinearMap.range_zero]
        rw [this]
        infer_instance
      push_neg at h0
      obtain ⟨i0, hi0⟩ := h0
      have hker : LinearMap.ker (T i0) = ⊥ := by
        rcases hirr (LinearMap.ker (T i0)) (fun k x hx => by
          rw [LinearMap.mem_ker] at hx ⊢
          rw [hT, hx, map_zero]) with h | h
        · exact h
        · exact absurd (LinearMap.ker_eq_top.1 h) hi0
      set S := LinearMap.range (T i0) with hSdef
      have hSst : ∀ k, ∀ w ∈ S, s k w ∈ S := by
        rintro k _ ⟨x, rfl⟩
        exact ⟨ρ k x, hT i0 k x⟩
      have hSirr : ∀ S' : Submodule ℂ H, S' ≤ S → (∀ k, ∀ w ∈ S', s k w ∈ S') → S' = ⊥ ∨ S' = S := by
        intro S' hle hst
        rcases hirr (S'.comap (T i0)) (fun k x hx => by
          show T i0 (ρ k x) ∈ S'
          rw [hT]
          exact hst k _ hx) with h | h
        · left
          rw [eq_bot_iff]
          intro y hy
          obtain ⟨x, rfl⟩ := hle hy
          have : x ∈ S'.comap (T i0) := hy
          rw [h, Submodule.mem_bot] at this
          rw [this, map_zero]
          exact Submodule.zero_mem _
        · right
          apply le_antisymm hle
          rintro _ ⟨x, rfl⟩
          have : x ∈ S'.comap (T i0) := by rw [h]; trivial
          exact this
      haveI hfin := hA S inferInstance hSst hSirr
      refine Submodule.finiteDimensional_of_le
        (S₂ := sSup {S' | ∃ T : H →ₗ[ℂ] H, S' = S.map T ∧ ∀ k, ∀ w ∈ S, T (s k w) = s k (T w)})
        (iSup_le fun i => ?_)
      let e := LinearEquiv.ofInjective (T i0) (LinearMap.ker_eq_bot.1 hker)
      obtain ⟨C, hC⟩ := Submodule.exists_isCompl S
      let P : H →ₗ[ℂ] S := Submodule.linearProjOfIsCompl S C hC
      let B : H →ₗ[ℂ] H := T i ∘ₗ e.symm.toLinearMap ∘ₗ P
      have hB : ∀ x, B (T i0 x) = T i x := by
        intro x
        have h1 : (e x : H) = T i0 x := LinearEquiv.ofInjective_apply _ _
        have h2 : P (T i0 x) = e x := by
          rw [← h1]
          exact Submodule.linearProjOfIsCompl_apply_left hC (e x)
        simp only [B, LinearMap.comp_apply, LinearEquiv.coe_coe, h2, LinearEquiv.symm_apply_apply]
      have hR : LinearMap.range (T i) = S.map B := by
        ext y
        constructor
        · rintro ⟨x, rfl⟩
          exact ⟨T i0 x, ⟨x, rfl⟩, hB x⟩
        · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
          exact ⟨x, (hB x).symm⟩
      apply le_sSup
      refine ⟨B, hR, ?_⟩
      rintro k _ ⟨x, rfl⟩
      rw [← hT i0 k x, hB, hB, hT]
    · push_neg at hirr
      obtain ⟨E', hE'st, hbot, htop⟩ := hirr
      have h1 : Module.finrank ℂ E' < Module.finrank ℂ E := Submodule.finrank_lt htop
      let ρ' : Kt → Module.End ℂ E' := fun k => (ρ k).restrict (hE'st k)
      let T' : ι → E' →ₗ[ℂ] H := fun i => T i ∘ₗ E'.subtype
      have hT' : ∀ i k x, T' i (ρ' k x) = s k (T' i x) := fun i k x => hT i k x
      haveI hW' := ih E' (by omega) ρ' ι T' hT'
      set W' := ⨆ i, LinearMap.range (T' i) with hW'def
      have hW'st : ∀ k, ∀ w ∈ W', s k w ∈ W' := by
        intro k w hw
        refine Submodule.iSup_induction _ (motive := fun w => s k w ∈ W') hw ?_ ?_ ?_
        · rintro i _ ⟨x, rfl⟩
          exact Submodule.mem_iSup_of_mem i ⟨ρ' k x, hT' i k x⟩
        · rw [map_zero]; exact Submodule.zero_mem _
        · intro a b ha hb
          rw [map_add]
          exact Submodule.add_mem _ ha hb
      let Q : H →ₗ[ℂ] H := LinearMap.id - (W'.starProjection : H →ₗ[ℂ] H)
      have hQ : ∀ y, Q y = y - W'.starProjection y := fun y => rfl
      have hQK : ∀ k y, Q (s k y) = s k (Q y) := by
        intro k y
        rw [hQ, hQ, map_sub, starProjection_comm hs W' hW'st]
      have hQW : ∀ w ∈ W', Q w = 0 := by
        intro w hw
        rw [hQ, Submodule.starProjection_eq_self_iff.2 hw, sub_self]
      have hle : ∀ i, E' ≤ LinearMap.ker (Q ∘ₗ T i) := by
        intro i x hx
        rw [LinearMap.mem_ker, LinearMap.comp_apply]
        exact hQW _ (Submodule.mem_iSup_of_mem i ⟨⟨x, hx⟩, rfl⟩)
      let ρ'' : Kt → Module.End ℂ (E ⧸ E') := fun k => E'.mapQ E' (ρ k) (fun x hx => hE'st k x hx)
      let T'' : ι → (E ⧸ E') →ₗ[ℂ] H := fun i => E'.liftQ (Q ∘ₗ T i) (hle i)
      have hT'' : ∀ i k x, T'' i (ρ'' k x) = s k (T'' i x) := by
        intro i k x
        induction x using Submodule.Quotient.induction_on with
        | _ x =>
          simp only [ρ'', T'', Submodule.mapQ_apply, Submodule.liftQ_apply, LinearMap.comp_apply]
          rw [hT, hQK]
      have h2 : Module.finrank ℂ (E ⧸ E') < Module.finrank ℂ E := by
        have := Submodule.finrank_quotient_add_finrank E'
        have h3 : Module.finrank ℂ E' ≠ 0 := fun h => hbot (Submodule.finrank_eq_zero.1 h)
        omega
      haveI hW'' := ih (E ⧸ E') (by omega) ρ'' ι T'' hT''
      refine Submodule.finiteDimensional_of_le (S₂ := W' ⊔ ⨆ i, LinearMap.range (T'' i)) (iSup_le fun i => ?_)
      rintro _ ⟨x, rfl⟩
      have e : T i x = W'.starProjection (T i x) + Q (T i x) := by rw [hQ]; abel
      rw [e]
      refine Submodule.add_mem_sup (W'.starProjection_apply_mem _) ?_
      exact Submodule.mem_iSup_of_mem i ⟨Submodule.Quotient.mk x, by simp [T'']⟩
end GlobalTheory.KAvgFinite
