-- Prove2me | solution 1 for GlobalTheory.Grid.Sep.multT_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T00:35:06.621124+00:00
-- url     : https://prove2.me/submissions/0727be35-49cf-43e0-a28e-8d1fb071ce5a

import Mathlib
import Definitions.hex_f3.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SobolevContinuousFormGardingVector
import Definitions.hex_1d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocallyCompactSecondCountableT2
import Definitions.hex_4b.hex_85.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_HilbertSchurUnitaryIrreducibleScalar
import Definitions.hex_f1.hex_32.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MultiplicitySpaceEqZeroOfApplyNonzeroTensorZero
import Definitions.hex_11.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MultTEqZero
import Theorems.hex_88.hex_4d.Thm_GlobalTheory_Grid_Sep_density_sob
import Theorems.hex_26.hex_b0.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_sum
import Theorems.hex_9f.hex_9b.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_zero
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
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_c1.hex_db.Thm_Formalism_IndefR_Mult_mem_multT
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_3e.hex_c2.Thm_GlobalTheory_FockCompare_Chart_sm
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_bd.hex_a3.Thm_GlobalTheory_MultMem_LinOn_sum
import Theorems.hex_66.hex_cb.Thm_GlobalTheory_SmVec_conj_mem_UH
import Theorems.hex_f8.hex_2d.Thm_GlobalTheory_SmVec_sigma_mem
import Theorems.hex_93.hex_c2.Thm_GlobalTheory_SmVec_sm_eq
import Theorems.hex_47.hex_d0.Thm_GlobalTheory_SmVec_trRep_conj
import Theorems.hex_7f.hex_1e.Thm_GlobalTheory_SmVec_word_cons
import Theorems.hex_5f.hex_1a.Thm_GlobalTheory_SmVec_word_nil
import Theorems.hex_34.hex_cf.Thm_GlobalTheory_eq_zero_of_tprodInnerFun
import Theorems.hex_e1.hex_00.Thm_GlobalTheory_tprodInnerFun_tprod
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
import Theorems.hex_61.hex_9b.Thm_UpperTheory_MU_add
import Theorems.hex_1c.hex_61.Thm_UpperTheory_MU_smul
import Theorems.hex_f4.hex_2f.Thm_UpperTheory_MU_zero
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
attribute [local simp] GlobalTheory.LocalLattice.hermPairing_apply
attribute [local simp] GlobalTheory.SmVec.word_cons
attribute [local simp] GlobalTheory.SmVec.word_nil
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


section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.IndefR.Mult GlobalTheory.SmVec MeasureTheory Matrix
open scoped TensorProduct InnerProductSpace Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.Grid.Sep
private theorem sum_smul_T_update_eq_zero_of_sum_eq_zero {D : D7} {θ : D.what₂.Tau → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ)} {V : HSp D}
    {S : D.what₂.Tau → SPar} {M : DSModel V S} {T : MMap M} (heq : ∀ τ, ∀ g ∈ Formalism.QuantumDeterminants.UH (gramAt D V τ), ∀ (v : M.Vec) (w : M.sm τ),
      (w : M.H τ) = M.rep τ g (v τ) → T (Function.update v τ w) = rTr V (atTau θ V τ g) (T v))
    (hct : ∀ τ (v : M.Vec) (x : GA D V), ∃ ℓ : M.H τ →ₗ[ℂ] ℂ, Sobolev₂ (lieAt V τ) (M.rep τ) ℓ ∧
      ∀ w : M.sm τ, ℓ w = T (Function.update v τ w) x)
    (τ : D.what₂.Tau) (A : M.sm τ →ₗ[ℂ] M.sm τ) {ι : Type} [Fintype ι]
    (c : ι → ℂ) (v : ι → M.Vec) (h : ∑ i, c i • T (v i) = 0) :
    ∑ i, c i • T (Function.update (v i) τ (A (v i τ))) = 0 := by
  classical
  have : CompleteSpace (M.H τ) := (M.ds τ).1
  have hsm : M.sm τ = smSub (gramAt D V τ) (trRep (M.σ τ) (M.fr τ)) := sm_eq M τ
  have hσ : IsURepOn (UJset (M.ε τ)) (M.σ τ) := (M.ds τ).2.2.1
  have hirr : IsIrredOn (UJset (M.ε τ)) (M.σ τ) := (M.ds τ).2.2.2.1
  funext x
  choose ℓ hℓ hℓT using fun i => hct τ (v i) x
  obtain ⟨A', hA'⟩ := LinearMap.exists_extend ((M.sm τ).subtype ∘ₗ A)
  have hA'' : ∀ w : M.sm τ, A' (w : M.H τ) = (A w : M.H τ) := fun w => LinearMap.congr_fun hA' w
  have hvs : ∀ i, c i • ((v i τ : M.sm τ) : M.H τ) ∈ smSub (gramAt D V τ) (trRep (M.σ τ) (M.fr τ)) := by
    intro i
    rw [← hsm]
    exact (M.sm τ).smul_mem _ (v i τ).2
  have hAs : ∀ i, A' (c i • ((v i τ : M.sm τ) : M.H τ)) ∈ smSub (gramAt D V τ) (trRep (M.σ τ) (M.fr τ)) := by
    intro i
    rw [map_smul, hA'', ← hsm]
    exact (M.sm τ).smul_mem _ (A (v i τ)).2
  have hrel : ∀ g ∈ UJset (M.ε τ), ∑ i, ℓ i (M.σ τ g (c i • ((v i τ : M.sm τ) : M.H τ))) = 0 := by
    intro g hg
    have hg' : (M.fr τ)⁻¹ * g * M.fr τ ∈ Formalism.QuantumDeterminants.UH (gramAt D V τ) :=
      conj_mem_UH (M.fr_unit τ) (M.fr_gram τ) hg
    have hrep : ∀ w, M.σ τ g w = M.rep τ ((M.fr τ)⁻¹ * g * M.fr τ) w := fun w => by
      rw [show M.rep τ ((M.fr τ)⁻¹ * g * M.fr τ) = trRep (M.σ τ) (M.fr τ) ((M.fr τ)⁻¹ * g * M.fr τ) from rfl,
        trRep_conj (M.fr_unit τ)]
    have hmemw : ∀ i, M.σ τ g (v i τ) ∈ M.sm τ := fun i => by
      have h2 := sigma_mem (M.fr_unit τ) (M.fr_gram τ) hσ (by rw [← hsm]; exact (v i τ).2) hg
      rwa [← hsm] at h2
    have hT1 : ∀ i, ℓ i (M.σ τ g (v i τ)) = T (v i) (x * atTau θ V τ ((M.fr τ)⁻¹ * g * M.fr τ)) := fun i =>
      (hℓT i ⟨_, hmemw i⟩).trans (congrFun (heq τ _ hg' (v i) ⟨_, hmemw i⟩ (hrep _)) x)
    simp only [map_smul, hT1]
    have h1 := congrFun h (x * atTau θ V τ ((M.fr τ)⁻¹ * g * M.fr τ))
    simpa only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply] using h1
  have key := density_sob (M.fr_unit τ) (M.fr_gram τ) hσ hirr ℓ (fun i => hℓ i)
    (fun i => c i • ((v i τ : M.sm τ) : M.H τ)) hvs hrel A' hAs
  have e : ∀ i, c i • T (Function.update (v i) τ (A (v i τ))) x =
      ℓ i (A' (c i • ((v i τ : M.sm τ) : M.H τ))) := by
    intro i
    rw [map_smul, map_smul, hA'', hℓT i]
  rw [Finset.sum_apply, Pi.zero_apply]
  simp only [Pi.smul_apply]
  rw [Finset.sum_congr rfl fun i _ => e i]
  exact key
variable {D : D7} {θ : D.what₂.Tau → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ)} {V : HSp D}
  {S : D.what₂.Tau → SPar} {M : DSModel V S} {J : Set (GA D V)} {χ : GA D V → ℂ}
private theorem sum_smul_T_map_eq_zero_of_sum_eq_zero {D : D7} {θ : D.what₂.Tau → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ)} {V : HSp D}
    {S : D.what₂.Tau → SPar} {M : DSModel V S} {T : MMap M} (heq : ∀ τ, ∀ g ∈ Formalism.QuantumDeterminants.UH (gramAt D V τ), ∀ (v : M.Vec) (w : M.sm τ),
      (w : M.H τ) = M.rep τ g (v τ) → T (Function.update v τ w) = rTr V (atTau θ V τ g) (T v))
    (hct : ∀ τ (v : M.Vec) (x : GA D V), ∃ ℓ : M.H τ →ₗ[ℂ] ℂ, Sobolev₂ (lieAt V τ) (M.rep τ) ℓ ∧
      ∀ w : M.sm τ, ℓ w = T (Function.update v τ w) x)
    (A : ∀ τ, M.sm τ →ₗ[ℂ] M.sm τ) {ι : Type} [Fintype ι]
    (c : ι → ℂ) (v : ι → M.Vec) (h : ∑ i, c i • T (v i) = 0) : ∑ i, c i • T (fun τ => A τ (v i τ)) = 0 := by
  classical
  have step : ∀ s : Finset D.what₂.Tau,
      ∑ i, c i • T (fun τ => if τ ∈ s then A τ (v i τ) else v i τ) = 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using h
    | @insert a s ha ih =>
      have h1 := sum_smul_T_update_eq_zero_of_sum_eq_zero heq hct a (A a) c (fun i τ => if τ ∈ s then A τ (v i τ) else v i τ) ih
      have hva : ∀ i, (if a ∈ s then A a (v i a) else v i a) = v i a := fun i => by simp [ha]
      have hv : ∀ i, (fun τ => if τ ∈ insert a s then A τ (v i τ) else v i τ) =
          Function.update (fun τ => if τ ∈ s then A τ (v i τ) else v i τ) a (A a (v i a)) := by
        intro i
        funext τ
        by_cases hτ : τ = a
        · subst hτ
          simp [ha]
        · rw [Function.update_of_ne hτ]
          simp [hτ]
      simp only [hva] at h1
      simp only [hv]
      exact h1
  simpa using step Finset.univ
private theorem sobCont_zero_twisted_operators {n : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (Lie : Set (Matrix (Fin n) (Fin n) ℂ)) (σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)) :
    Sobolev₂ Lie σ (0 : H →ₗ[ℂ] ℂ) :=
  ⟨[], 0, by simp, fun w _ => by simp⟩
private theorem sobCont_add_twisted_operators {n : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {Lie : Set (Matrix (Fin n) (Fin n) ℂ)} {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} {ℓ ℓ' : H →ₗ[ℂ] ℂ}
    (h : Sobolev₂ Lie σ ℓ) (h' : Sobolev₂ Lie σ ℓ') : Sobolev₂ Lie σ (ℓ + ℓ') := by
  obtain ⟨S, C, hS, hC⟩ := h
  obtain ⟨S', C', hS', hC'⟩ := h'
  refine ⟨S ++ S', |C| + |C'|, fun l hl => ?_, fun w hw => ?_⟩
  · rcases List.mem_append.1 hl with hl | hl
    · exact hS l hl
    · exact hS' l hl
  · have e1 := hC w hw
    have e2 := hC' w hw
    have p1 : 0 ≤ (S.map fun l => ‖l.foldr (dRep σ) w‖).sum := List.sum_nonneg fun y hy => by
      obtain ⟨l, _, rfl⟩ := List.mem_map.1 hy
      exact norm_nonneg _
    have p2 : 0 ≤ (S'.map fun l => ‖l.foldr (dRep σ) w‖).sum := List.sum_nonneg fun y hy => by
      obtain ⟨l, _, rfl⟩ := List.mem_map.1 hy
      exact norm_nonneg _
    rw [List.map_append, List.sum_append, LinearMap.add_apply]
    have e3 := norm_add_le (ℓ w) (ℓ' w)
    nlinarith [mul_le_mul_of_nonneg_right (le_abs_self C) p1, mul_le_mul_of_nonneg_right (le_abs_self C') p2,
      mul_nonneg (abs_nonneg C) p2, mul_nonneg (abs_nonneg C') p1]
private theorem sobCont_smul_twisted_operators {n : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {Lie : Set (Matrix (Fin n) (Fin n) ℂ)} {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} {ℓ : H →ₗ[ℂ] ℂ}
    (h : Sobolev₂ Lie σ ℓ) (c : ℂ) : Sobolev₂ Lie σ (c • ℓ) := by
  obtain ⟨S, C, hS, hC⟩ := h
  refine ⟨S, ‖c‖ * C, hS, fun w hw => ?_⟩
  rw [LinearMap.smul_apply, norm_smul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hC w hw) (norm_nonneg c)
private theorem equivariant_and_sobCont_slice {T : MMap M} (hT : T ∈ Mult θ M J χ) :
    (∀ τ, ∀ g ∈ Formalism.QuantumDeterminants.UH (gramAt D V τ), ∀ (v : M.Vec) (w : M.sm τ),
      (w : M.H τ) = M.rep τ g (v τ) → T (Function.update v τ w) = rTr V (atTau θ V τ g) (T v)) ∧
    (∀ τ (v : M.Vec) (x : GA D V), ∃ ℓ : M.H τ →ₗ[ℂ] ℂ, Sobolev₂ (lieAt V τ) (M.rep τ) ℓ ∧
      ∀ w : M.sm τ, ℓ w = T (Function.update v τ w) x) := by
  induction hT using Submodule.span_induction with
  | mem T hT => exact ⟨hT.equiv, hT.cont⟩
  | zero =>
    refine ⟨fun τ g _ v w _ => ?_, fun τ v y => ⟨0, sobCont_zero_twisted_operators _ _, fun w => ?_⟩⟩
    · simp only [MultilinearMap.zero_apply]
      rfl
    · simp
  | add T T' _ _ hT hT' =>
    refine ⟨fun τ g hg v w hw => ?_, fun τ v y => ?_⟩
    · rw [MultilinearMap.add_apply, MultilinearMap.add_apply, hT.1 τ g hg v w hw, hT'.1 τ g hg v w hw]
      rfl
    · obtain ⟨ℓ, h1, h2⟩ := hT.2 τ v y
      obtain ⟨ℓ', h1', h2'⟩ := hT'.2 τ v y
      exact ⟨ℓ + ℓ', sobCont_add_twisted_operators h1 h1', fun w => by simp [h2, h2']⟩
  | smul c T _ hT =>
    refine ⟨fun τ g hg v w hw => ?_, fun τ v y => ?_⟩
    · rw [MultilinearMap.smul_apply, MultilinearMap.smul_apply, hT.1 τ g hg v w hw]
      rfl
    · obtain ⟨ℓ, h1, h2⟩ := hT.2 τ v y
      exact ⟨c • ℓ, sobCont_smul_twisted_operators h1 c, fun w => by simp [h2]⟩
end GlobalTheory.Grid.Sep
end
end

set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.IndefR.Mult GlobalTheory.SmVec MeasureTheory Matrix
open scoped TensorProduct InnerProductSpace Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Grid GlobalTheory.Grid.Sep
variable {D : D7} {θ : D.what₂.Tau → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ)} {V : HSp D}
  {S : D.what₂.Tau → SPar} {M : DSModel V S} {J : Set (GA D V)} {χ : GA D V → ℂ}
namespace GlobalTheory.Grid.Sep
theorem _root_.solution {u : (⨂[ℂ] τ, M.sm τ) →ₗ[ℂ] (GA D V → ℂ)} (hu : u ∈ MultT θ M J χ) {x : ⨂[ℂ] τ, M.sm τ}
    (hx : x ≠ 0) (h : u x = 0) : u = 0 := by
  classical
  obtain ⟨T, rfl⟩ : ∃ T : MMap M, u = PiTensorProduct.lift T :=
    ⟨PiTensorProduct.lift.symm u, (LinearEquiv.apply_symm_apply _ u).symm⟩
  have hTm : T ∈ Mult θ M J χ := by
    have h1 := (mem_multT θ M J χ _).1 hu
    rwa [LinearEquiv.symm_apply_apply] at h1
  have hw := equivariant_and_sobCont_slice hTm
  have huT : ∀ w : M.Vec, PiTensorProduct.lift T (PiTensorProduct.tprod ℂ w) = T w :=
    fun w => PiTensorProduct.lift.tprod w
  have hxs : x ∈ Submodule.span ℂ (Set.range (PiTensorProduct.tprod ℂ)) := by
    rw [PiTensorProduct.span_tprod_eq_top]
    trivial
  obtain ⟨f, hf⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hxs
  have hxsum : x = ∑ a : f.support, f a • PiTensorProduct.tprod ℂ (a : M.Vec) := by
    rw [← hf, Finsupp.sum, ← Finset.sum_coe_sort]
  have h0 : ∑ a : f.support, f a • T a = 0 := by
    rw [hxsum, map_sum] at h
    simpa only [map_smul, huT] using h
  obtain ⟨w', hw'⟩ : ∃ w' : M.Vec, tprodInnerFun w' x ≠ 0 := by
    by_contra hne
    push_neg at hne
    exact hx (eq_zero_of_tprodInnerFun x hne)
  apply PiTensorProduct.ext
  apply MultilinearMap.ext
  intro w
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.zero_apply]
  rw [huT]
  let A : ∀ τ, M.sm τ →ₗ[ℂ] M.sm τ := fun τ => (innerSL ℂ (w' τ)).toLinearMap.smulRight (w τ)
  have h1 := sum_smul_T_map_eq_zero_of_sum_eq_zero hw.1 hw.2 A (fun a : f.support => f a) (fun a => (a : M.Vec)) h0
  have hA : ∀ a : f.support, T (fun τ => A τ ((a : M.Vec) τ)) =
      (∏ τ, ⟪w' τ, (a : M.Vec) τ⟫_ℂ) • T w := fun a =>
    MultilinearMap.map_smul_univ T (fun τ => ⟪w' τ, (a : M.Vec) τ⟫_ℂ) w
  simp only [hA, smul_smul, ← Finset.sum_smul] at h1
  have hs : ∑ a : f.support, f a * ∏ τ, ⟪w' τ, (a : M.Vec) τ⟫_ℂ = tprodInnerFun w' x := by
    rw [hxsum, map_sum]
    simp only [map_smul, tprodInnerFun_tprod, smul_eq_mul]
  rw [hs] at h1
  exact (smul_eq_zero.1 h1).resolve_left hw'
end GlobalTheory.Grid.Sep
