-- Prove2me | solution 1 for GlobalTheory.KTypeHighest.ktype_highest_weight
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T06:25:32.038798+00:00
-- url     : https://prove2.me/submissions/36b42c88-b228-4da1-b2a0-bb7261ba4eb5

import Mathlib
import Definitions.hex_59.hex_a5.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_PseudoCoefficientSeparation
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_1a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementE
import Definitions.hex_8a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementB
import Definitions.hex_53.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_KStableSubspaceHasWeightVectorStatement
import Definitions.hex_ea.hex_96.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FiniteTorusWeightsFiniteDimensionalSubspaceStatement
import Definitions.hex_38.hex_60.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MaxCompactSpanHighestWeightLineStatement
import Definitions.hex_d8.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsKEquivariantGraphGoursatStatement
import Definitions.hex_3d.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MaxCompactIrreducibleHasHighestWeightAndIso
import Theorems.hex_90.hex_52.Thm_GlobalTheory_KTypeHighest_idxSum_add
import Theorems.hex_4b.hex_8b.Thm_GlobalTheory_KTypeHighest_idxSum_root
import Theorems.hex_88.hex_de.Thm_GlobalTheory_KTypeHighest_not_cdom_add_root
import Theorems.hex_6a.hex_a3.Thm_GlobalTheory_KTypeHighest_mem_orbSpan
import Theorems.hex_4a.hex_41.Thm_GlobalTheory_KTypeHighest_orbSpan_le
import Theorems.hex_3a.hex_d8.Thm_GlobalTheory_KTypeHighest_orbSpan_kstable
import Theorems.hex_39.hex_92.Thm_GlobalTheory_KTypeHighest_isWtOn_add
import Theorems.hex_f9.hex_c5.Thm_GlobalTheory_KTypeHighest_isWtOn_comp
import Theorems.hex_e2.hex_43.Thm_GlobalTheory_KTypeHighest_orth_kstable
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_3c.hex_76.Thm_GlobalTheory_AdelicU_embOverOf_val
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_b0.hex_b7.Thm_GlobalTheory_AdelicU_restrictedEquiv_apply
import Theorems.hex_45.hex_84.Thm_GlobalTheory_GKModule_mem_kFinVec
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_d7.hex_9e.Thm_GlobalTheory_IndefiniteRowSideFullHecke_InvariantRadonFibre_fibreIntegral_mk
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_7b.hex_f0.Thm_GlobalTheory_RestrMeas_normHaar_self
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_9e.hex_06.Thm_GlobalTheory_SmoothGlob_stdOp_apply
import Theorems.hex_56.hex_28.Thm_GlobalTheory_T_K_stable_subspace_has_weight_vector
import Theorems.hex_e9.hex_38.Thm_GlobalTheory_T_exists_kEquivariant_graph_goursat
import Theorems.hex_ef.hex_6c.Thm_GlobalTheory_T_finite_torusWeights_finiteDimensional_subspace
import Theorems.hex_9f.hex_0b.Thm_GlobalTheory_T_maxCompactSpan_highestWeight_line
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
open MeasureTheory Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.FlagMeas GlobalTheory.GKModule GlobalTheory.RealInd GlobalTheory.OpTrace
open GlobalTheory.SmoothGlob (lieSet)
open GlobalTheory.Dec (IsHaarSub HasInfChar UEquiv gelfVal)
open GlobalTheory.Orb (IsPseudoCoeff ujMat ujRep)
open scoped InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.KTypeHighest
variable {n : ℕ}
namespace GlobalTheory.KTypeHighest
theorem _root_.solution : ∀ (n : ℕ) (ε : Fin n → Bool) (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (ρ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)), Formalism.QuantumDeterminants.IsCRepOn (UJset ε) ρ → (∀ v, ContinuousOn (fun g => ρ g v) (UJset ε)) → (∀ k ∈ Kset ε, ∀ v, ‖ρ k v‖ = ‖v‖) → (∀ S : Submodule ℂ H, FiniteDimensional ℂ S → S ≠ ⊥ → IsKStableOn ε ρ S → (∀ S' : Submodule ℂ H, S' ≤ S → IsKStableOn ε ρ S' → S' = ⊥ ∨ S' = S) → ∃ Λ, IsKTypeOf ε ρ Λ S) ∧ ∀ (Λ : Fin n → ℝ) (S S' : Submodule ℂ H), IsKTypeOf ε ρ Λ S → IsKTypeOf ε ρ Λ S' → ∃ B : H →L[ℂ] H, (∀ k ∈ Kset ε, ∀ u, B (ρ k u) = ρ k (B u)) ∧ S.map (B : H →ₗ[ℂ] H) = S' := by
  intro n ε H _ _ _ ρ hrep hcont hiso
  refine ⟨?_, ?_⟩
  · intro S hfin hne hKS hirr
    classical
    obtain ⟨F, hF⟩ := GlobalTheory.T.finite_torusWeights_finiteDimensional_subspace n ε H ρ S hfin
    let Wt : Finset (Fin n → ℝ) :=
      F.filter (fun μ => ∃ v ∈ S, v ≠ 0 ∧ IsWtOn (Formalism.REAL.Kset ε) ρ μ v)
    obtain ⟨μ0, v0, hv0S, hv00, hv0w⟩ := GlobalTheory.T.K_stable_subspace_has_weight_vector n ε H ρ hrep hcont hiso S hfin hKS hne
    have hWne : Wt.Nonempty :=
      ⟨μ0, Finset.mem_filter.2 ⟨hF μ0 v0 hv0S hv00 hv0w, v0, hv0S, hv00, hv0w⟩⟩
    obtain ⟨Λ, hΛW, hΛmin⟩ := Finset.exists_min_image Wt idxSum hWne
    obtain ⟨-, w, hwS, hw0, hww⟩ := Finset.mem_filter.1 hΛW
    have hraise : ∀ a b : Fin n, a < b → ε a = ε b → ∀ x ∈ S,
        IsWtOn (Formalism.REAL.Kset ε) ρ (Λ + Formalism.REAL.root a b) x → x = 0 := by
      intro a b hab _ x hxS hxw
      by_contra hx0
      have hmem : Λ + Formalism.REAL.root a b ∈ Wt :=
        Finset.mem_filter.2 ⟨hF _ x hxS hx0 hxw, x, hxS, hx0, hxw⟩
      have h1 := hΛmin _ hmem
      rw [idxSum_add, idxSum_root] at h1
      have : ((a : ℕ) : ℝ) < (b : ℕ) := by exact_mod_cast hab
      linarith
    obtain ⟨hdom, -⟩ := GlobalTheory.T.maxCompactSpan_highestWeight_line n ε H ρ hrep hcont hiso S hfin hKS Λ w hwS hw0 hww hraise
    have hUS : orbSpan ε ρ w ≤ S := orbSpan_le hKS hwS
    have hwU : w ∈ orbSpan ε ρ w := mem_orbSpan hrep.1 w
    have hUeq : orbSpan ε ρ w = S := by
      rcases hirr _ hUS (orbSpan_kstable hrep w) with h | h
      · rw [h] at hwU; exact absurd ((Submodule.mem_bot ℂ).1 hwU) hw0
      · exact h
    refine ⟨Λ, hfin, hKS, hirr, ⟨w, hwS, hw0, hww⟩, ?_⟩
    intro μ v hvS hv0 hvw
    exact hdom μ v (by rw [orbSpan] at hUeq; rw [hUeq]; exact hvS) hv0 hvw
  · intro Λ S S' hS hS'
    obtain ⟨hfin, hKS, hirr, ⟨w, hwS, hw0, hww⟩, hdom⟩ := hS
    obtain ⟨hfin', hKS', hirr', ⟨w', hwS', hw0', hww'⟩, hdom'⟩ := hS'
    by_cases hSS : S = S'
    · subst hSS
      exact ⟨ContinuousLinearMap.id ℂ H, fun k _ u => rfl, by simp⟩
    have hbot : S ⊓ S' = ⊥ := by
      have hK : IsKStableOn ε ρ (S ⊓ S') := fun k hk v hv => ⟨hKS k hk v hv.1, hKS' k hk v hv.2⟩
      rcases hirr (S ⊓ S') inf_le_left hK with h | h
      · exact h
      · exfalso
        have hle : S ≤ S' := by rw [← h]; exact inf_le_right
        rcases hirr' S hle hKS with h2 | h2
        · rw [h2] at hwS; exact hw0 ((Submodule.mem_bot ℂ).1 hwS)
        · exact hSS h2
    have hfinT : FiniteDimensional ℂ (S ⊔ S' : Submodule ℂ H) := Submodule.finiteDimensional_sup S S'
    have hKT : IsKStableOn ε ρ (S ⊔ S') := by
      intro k hk v hv
      obtain ⟨s, hs, s', hs', rfl⟩ := Submodule.mem_sup.1 hv
      rw [map_add]
      exact Submodule.add_mem_sup (hKS k hk s hs) (hKS' k hk s' hs')
    have hsum0 : w + w' ≠ 0 := by
      intro h
      have h1 : w = -w' := eq_neg_of_add_eq_zero_left h
      have : w ∈ S ⊓ S' := ⟨hwS, by rw [h1]; exact S'.neg_mem hwS'⟩
      rw [hbot] at this
      exact hw0 ((Submodule.mem_bot ℂ).1 this)
    have hsumT : w + w' ∈ S ⊔ S' := Submodule.add_mem_sup hwS hwS'
    have hraise : ∀ a b : Fin n, a < b → ε a = ε b → ∀ x ∈ S ⊔ S',
        IsWtOn (Formalism.REAL.Kset ε) ρ (Λ + Formalism.REAL.root a b) x → x = 0 := by
      intro a b hab _ x hx hxw
      obtain ⟨s, hs, s', hs', rfl⟩ := Submodule.mem_sup.1 hx
      obtain ⟨h1, h2⟩ := isWtOn_comp hKS hKS' hbot hs hs' hxw
      have e1 : s = 0 := by
        by_contra h0; exact not_cdom_add_root ε Λ hab (hdom _ s hs h0 h1)
      have e2 : s' = 0 := by
        by_contra h0; exact not_cdom_add_root ε Λ hab (hdom' _ s' hs' h0 h2)
      rw [e1, e2, add_zero]
    obtain ⟨-, huniq⟩ := GlobalTheory.T.maxCompactSpan_highestWeight_line n ε H ρ hrep hcont hiso (S ⊔ S') hfinT hKT Λ (w + w') hsumT hsum0
      (isWtOn_add hww hww') hraise
    have hUT : orbSpan ε ρ (w + w') ≤ S ⊔ S' := orbSpan_le hKT hsumT
    have hUK := orbSpan_kstable hrep (w + w')
    have hwU : w + w' ∈ orbSpan ε ρ (w + w') := mem_orbSpan hrep.1 (w + w')
    have hUS : orbSpan ε ρ (w + w') ⊓ S = ⊥ := by
      have hK : IsKStableOn ε ρ (orbSpan ε ρ (w + w') ⊓ S) :=
        fun k hk v hv => ⟨hUK k hk v hv.1, hKS k hk v hv.2⟩
      rcases hirr _ inf_le_right hK with h | h
      · exact h
      · exfalso
        have hw1 : w ∈ orbSpan ε ρ (w + w') := by
          have : w ∈ orbSpan ε ρ (w + w') ⊓ S := by rw [h]; exact hwS
          exact this.1
        obtain ⟨c, hc⟩ := huniq w hw1 hww
        have e : c • w' = w - c • w := by
          rw [smul_add] at hc
          rw [eq_sub_iff_add_eq, add_comm]; exact hc.symm
        have hm : c • w' ∈ S ⊓ S' := ⟨by rw [e]; exact S.sub_mem hwS (S.smul_mem c hwS), S'.smul_mem c hwS'⟩
        rw [hbot] at hm
        rcases smul_eq_zero.1 ((Submodule.mem_bot ℂ).1 hm) with h0 | h0
        · rw [h0, zero_smul] at hc; exact hw0 hc
        · exact hw0' h0
    have hUS' : orbSpan ε ρ (w + w') ⊓ S' = ⊥ := by
      have hK : IsKStableOn ε ρ (orbSpan ε ρ (w + w') ⊓ S') :=
        fun k hk v hv => ⟨hUK k hk v hv.1, hKS' k hk v hv.2⟩
      rcases hirr' _ inf_le_right hK with h | h
      · exact h
      · exfalso
        have hw1 : w' ∈ orbSpan ε ρ (w + w') := by
          have : w' ∈ orbSpan ε ρ (w + w') ⊓ S' := by rw [h]; exact hwS'
          exact this.1
        obtain ⟨c, hc⟩ := huniq w' hw1 hww'
        have e : c • w = w' - c • w' := by
          rw [smul_add] at hc
          rw [eq_sub_iff_add_eq]; exact hc.symm
        have hm : c • w ∈ S ⊓ S' := ⟨S.smul_mem c hwS, by rw [e]; exact S'.sub_mem hwS' (S'.smul_mem c hwS')⟩
        rw [hbot] at hm
        rcases smul_eq_zero.1 ((Submodule.mem_bot ℂ).1 hm) with h0 | h0
        · rw [h0, zero_smul] at hc; exact hw0' hc
        · exact hw0 h0
    have hUne : orbSpan ε ρ (w + w') ≠ ⊥ := by
      intro h; rw [h] at hwU; exact hsum0 ((Submodule.mem_bot ℂ).1 hwU)
    obtain ⟨φ, hφK, hφS⟩ := GlobalTheory.T.exists_kEquivariant_graph_goursat n ε H ρ S S' (orbSpan ε ρ (w + w')) hKS hKS' hUK hirr hirr' hbot hUT hUS
      hUS' hUne
    have hperp : IsKStableOn ε ρ Sᗮ := orth_kstable n ε H ρ hrep hcont hiso S hKS
    haveI : CompleteSpace S := FiniteDimensional.complete ℂ S
    let B : H →L[ℂ] H := (LinearMap.toContinuousLinearMap (φ ∘ₗ S.subtype)).comp S.orthogonalProjection
    have hB : ∀ u, B u = φ (S.orthogonalProjection u : H) := fun u => rfl
    have hPself : ∀ s ∈ S, (S.orthogonalProjection s : H) = s := fun s hs =>
      congrArg Subtype.val (Submodule.orthogonalProjection_mem_subspace_eq_self (⟨s, hs⟩ : S))
    have hPcomm : ∀ k ∈ Formalism.REAL.Kset ε, ∀ u, (S.orthogonalProjection (ρ k u) : H) = ρ k (S.orthogonalProjection u) := by
      intro k hk u
      have hsplit : u = (S.orthogonalProjection u : H) + (u - S.orthogonalProjection u) := by abel
      have hperpm : u - (S.orthogonalProjection u : H) ∈ Sᗮ := Submodule.sub_starProjection_mem_orthogonal (K := S) u
      conv_lhs => rw [hsplit, map_add, map_add]
      rw [Submodule.orthogonalProjection_mem_subspace_orthogonalComplement_eq_zero (hperp k hk _ hperpm),
        add_zero, hPself _ (hKS k hk _ (S.orthogonalProjection u).2)]
    refine ⟨B, fun k hk u => ?_, ?_⟩
    · rw [hB, hB, hPcomm k hk u, hφK k hk _ (S.orthogonalProjection u).2]
    · have : S.map (B : H →ₗ[ℂ] H) = S.map φ := by
        ext x
        simp only [Submodule.mem_map]
        constructor
        · rintro ⟨y, hy, rfl⟩; exact ⟨y, hy, by rw [ContinuousLinearMap.coe_coe, hB, hPself y hy]⟩
        · rintro ⟨y, hy, rfl⟩; exact ⟨y, hy, by rw [ContinuousLinearMap.coe_coe, hB, hPself y hy]⟩
      rw [this, hφS]
end GlobalTheory.KTypeHighest
