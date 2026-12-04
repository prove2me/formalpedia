-- Prove2me | solution 1 for GlobalTheory.PosScalRed.liftMat_inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T11:22:44.992729+00:00
-- url     : https://prove2.me/submissions/14e9fa80-15a9-492c-b42d-5d4165b1e85a

import Mathlib
import Definitions.hex_5c.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_RealLowestKTypeCoeffSquareIntegrable
import Definitions.hex_52.hex_43.Def_Formalism_LocalToGlobal_IndefiniteReal_BaseLiftsPackageOfPrimitiveLinks
import Definitions.hex_c6.hex_62.Def_Formalism_LocalToGlobal_IndefiniteReal_NormalDecomposition_LiftHeckeOperators
import Definitions.hex_f5.hex_5e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweUnram_eefddb7069b11965
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_d5.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinRepApply
import Definitions.hex_58.hex_8c.Def_Formalism_LocalToGlobal_IndefiniteReal_LiftCoordinatesInGoodPartFamily
import Definitions.hex_42.hex_e3.Def_Formalism_LocalToGlobal_IndefiniteReal_LiftGoodPartComplexEqRangeFamily
import Definitions.hex_89.hex_5d.Def_Formalism_LocalToGlobal_IndefiniteReal_EqZeroOfRangeAdjoint
import Definitions.hex_9d.hex_66.Def_Formalism_LocalToGlobal_IndefiniteReal_RationalAdjoints_RatThOfLiftTest
import Definitions.hex_82.hex_19.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_GoodProjectorUnitaryFormsModelLaws
import Definitions.hex_cd.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RangeGoodProjectorBaseLevelTwistedModel
import Definitions.hex_f0.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LiftScalarPosAllPlacesOfConjugateIdentity
import Theorems.hex_47.hex_11.Thm_GlobalTheory_PosScalRed_jL_eq_zero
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
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_42.hex_7f.Thm_Formalism_IndefR_Cx_CxData_HeckeRowsC_key
import Theorems.hex_30.hex_58.Thm_Formalism_IndefR_Cx_CxData_HeckeWC_key
import Theorems.hex_02.hex_c3.Thm_Formalism_IndefR_Cx_CxData_jL_toL
import Theorems.hex_b2.hex_38.Thm_Formalism_IndefR_Cx_CxData_tC_eq
import Theorems.hex_53.hex_12.Thm_Formalism_IndefR_Cx_eq_zero_of_range_adjoint
import Theorems.hex_32.hex_c4.Thm_Formalism_IndefR_Rat_lin_injective
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_23.hex_2b.Thm_Formalism_L2_Col_LocOp_adjoint
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_ce.hex_1f.Thm_Formalism_L2_Indef_ColData_invZ_B
import Theorems.hex_99.hex_ca.Thm_Formalism_L2_Indef_ColData_invZ_sE
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_9c.hex_35.Thm_GlobalTheory_LFun_val_inv
import Theorems.hex_58.hex_cd.Thm_GlobalTheory_LFun_val_mul
import Theorems.hex_c0.hex_3a.Thm_GlobalTheory_LFun_val_one
import Theorems.hex_29.hex_89.Thm_GlobalTheory_LGrp_checkFun_apply
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_LGrp_checkFun_checkFun
import Theorems.hex_d1.hex_ea.Thm_GlobalTheory_LGrp_lFactor_singleton
import Theorems.hex_66.hex_1f.Thm_GlobalTheory_LGrp_lFactor_zero
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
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
import Theorems.hex_f9.hex_85.Thm_P2M_Formalism_L2_Indef_ColData_invZ___f21f866b969d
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
attribute [local simp] Formalism.L2.Indef.ColData.invZ_B
attribute [local simp] Formalism.L2.Indef.ColData.invZ_sE
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.AdelicU.heightGL_one
attribute [local simp] GlobalTheory.AdelicU.height_one
attribute [local simp] GlobalTheory.AdelicU.infEmb_tmul
attribute [local simp] GlobalTheory.CMVal.coe_latticeSub
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.LFun.val_inv
attribute [local simp] GlobalTheory.LFun.val_mul
attribute [local simp] GlobalTheory.LFun.val_one
attribute [local simp] GlobalTheory.LGrp.checkFun_apply
attribute [local simp] GlobalTheory.LGrp.checkFun_checkFun
attribute [local simp] GlobalTheory.LGrp.lFactor_singleton
attribute [local simp] GlobalTheory.LGrp.lFactor_zero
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
attribute [local simp] P2M_Formalism_L2_Indef_ColData_invZ___f21f866b969d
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Polynomial
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.LiftRows
namespace GlobalTheory.PosScalRed
section General
variable {K : Type} [Field K] [NumberField K] [StarRing K] {Bs : DefBase K} {A : DefAmb Bs} (X : CxData A)
  {fc : DefSub A → DefFace Bs} (cr : Crd A fc) (b : Bool)
private theorem exists_rational_solution_of_semilinear {K E : Type*} [Field K] [AddCommGroup E] [Module ℂ E] (σ : K →+* ℂ) {d N : ℕ}
    (f : (Fin d → ℂ) →ₗ[ℂ] E) (hf : Function.Injective f) (ψ : Fin N → Module.Dual ℂ E)
    (hψ : ∀ e, (∀ i, ψ i e = 0) → e = 0) (hA : ∀ i l, ψ i (f (Pi.single l 1)) ∈ Set.range σ)
    (y : Fin d → ℂ) (hy : ∀ i, ψ i (f y) ∈ Set.range σ) : ∀ l, y l ∈ Set.range σ := by
  classical
  choose a ha using hA
  choose c hc using hy
  have key : ∀ (z : Fin d → ℂ) (i : Fin N), ψ i (f z) = ∑ l, σ (a i l) * z l := by
    intro z i
    have hz : z = ∑ l, z l • Pi.single l (1 : ℂ) := by
      ext m; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hz]
    simp only [map_sum, map_smul, ← ha, smul_eq_mul]
    exact Finset.sum_congr rfl fun l _ => mul_comm _ _
  have hinj : LinearMap.ker (Matrix.of a).mulVecLin = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro z hz
    have h1 : f (fun l => σ (z l)) = 0 := by
      apply hψ
      intro i
      rw [key]
      have hzi := congrFun hz i
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at hzi
      calc ∑ l, σ (a i l) * σ (z l) = σ (∑ l, a i l * z l) := by simp [map_sum, map_mul]
        _ = 0 := by rw [hzi, map_zero]
    have h2 := hf (h1.trans (map_zero f).symm)
    funext l
    have := congrFun h2 l
    simpa using this
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective (Matrix.of a).mulVecLin hinj
  have hg' : ∀ z, g ((Matrix.of a).mulVec z) = z := fun z => by
    have := congrArg (fun F => F z) hg
    simpa using this
  have hBA : LinearMap.toMatrix' g * Matrix.of a = 1 := by
    ext i j
    have := congrFun (hg' (Pi.single j 1)) i
    rw [← LinearMap.toMatrix'_mulVec g] at this
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_single_one] at this
    simpa [Matrix.one_apply, Pi.single_apply] using this
  have hAy : ((Matrix.of a).map σ).mulVec y = fun i => σ (c i) := by
    funext i
    rw [hc i, key]
    simp [Matrix.mulVec, dotProduct, Matrix.map_apply]
  have hy' : y = ((LinearMap.toMatrix' g).map σ).mulVec (fun i => σ (c i)) := by
    rw [← hAy, Matrix.mulVec_mulVec, ← Matrix.map_mul, hBA, Matrix.map_one _ (map_zero σ) (map_one σ),
      Matrix.one_mulVec]
  intro l
  refine ⟨((LinearMap.toMatrix' g).mulVec c) l, ?_⟩
  rw [hy']
  simp [Matrix.mulVec, dotProduct, map_sum, Matrix.map_apply]
end General
end GlobalTheory.PosScalRed
end

set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Polynomial
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.LiftRows
open GlobalTheory GlobalTheory.PosScalRed
variable {K : Type} [Field K] [NumberField K] [StarRing K] {Bs : DefBase K} {A : DefAmb Bs} (X : CxData A)
  {fc : DefSub A → DefFace Bs} (cr : Crd A fc) (b : Bool)
namespace GlobalTheory.PosScalRed
theorem _root_.solution (hK : X.KFormL) (hZ : X.CrdZL cr b) (hT : Formalism.IndefR.Rat.LiftTestB X b) (hKF : X.KForm b)
    (hEW : X.EWnorm b) (hnP : 0 < X.nP b) (j : Bs.J) (t : Bs.Tup) (hinjL : Function.Injective (cr.toL X.zs b j t))
    (hcol : ∀ k, X.tC cr b j t (Pi.single k 1) ∈ LinearMap.range (X.w0C b j))
    (x : Fin ((lv (fc X.zs) b).dZ j t) → K) (hx : (X.liftMat cr b j t).mulVec x = 0) : x = 0 := by
  classical
  have hw0 : Function.Injective (X.w0C b j) := by
    have h1 : Function.Injective (X.wC b j Bs.v0) := Formalism.IndefR.Rat.lin_injective _ (hKF j Bs.v0).1
    have h2 : Function.Injective (X.eW b j) := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro u hu
      have he := hEW j u u
      rw [hu, inner_zero_left] at he
      have hnP' : ((X.nP b : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hnP.ne'
      rcases mul_eq_zero.mp he.symm with h | h
      · exact absurd h hnP'
      · exact inner_self_eq_zero.mp h
    intro u u' h
    exact h1 (h2 h)
  obtain ⟨N, ψ, hψ, hψθ, hψw⟩ := hT j
  have hcolM : ∀ k, X.w0C b j (fun l => X.liftMatC cr b j t l k) = X.tC cr b j t (Pi.single k 1) := by
    intro k
    obtain ⟨y, hy⟩ := LinearMap.mem_range.mp (hcol k)
    show X.w0C b j (solve (X.w0C b j) (X.tC cr b j t (Pi.single k 1))) = _
    unfold solve
    rw [dif_pos ⟨y, hy⟩]
    exact (⟨y, hy⟩ : ∃ y, X.w0C b j y = X.tC cr b j t (Pi.single k 1)).choose_spec
  have htC : ∀ z : Fin ((lv (fc X.zs) b).dZ j t) → K,
      X.tC cr b j t (cpt Bs.v0.embedding z) = X.θ' j t (X.jL j t (cr.toL X.zs b j t z)) := by
    intro z
    rw [CxData.tC_eq, CxData.jL_toL]
  have hrat : ∀ l k, X.liftMatC cr b j t l k ∈ Set.range Bs.v0.embedding := by
    intro l k
    refine exists_rational_solution_of_semilinear _ (X.w0C b j) hw0 ψ hψ (fun i l => hψw i l) (fun l => X.liftMatC cr b j t l k) (fun i => ?_) l
    rw [hcolM k]
    have e1 : (Pi.single k (1 : ℂ) : Fin ((lv (fc X.zs) b).dZ j t) → ℂ) = cpt Bs.v0.embedding (Pi.single k (1 : K)) := by
      ext m; simp [cpt, Pi.single_apply]
    rw [e1, htC]
    exact hψθ t i _
  have hmap : (X.liftMat cr b j t).map Bs.v0.embedding = X.liftMatC cr b j t := by
    ext l k
    simp only [Matrix.map_apply, CxData.liftMat, kMat]
    unfold kOf
    have hr : ∃ a, Bs.v0.embedding a = X.liftMatC cr b j t l k := hrat l k
    rw [dif_pos hr]
    exact hr.choose_spec
  have hlin : ∀ z, X.tC cr b j t z = X.w0C b j ((X.liftMatC cr b j t).mulVec z) := by
    have : X.tC cr b j t = (X.w0C b j).comp (X.liftMatC cr b j t).mulVecLin := by
      refine LinearMap.pi_ext fun k c => ?_
      have hs : (Pi.single k c : Fin ((lv (fc X.zs) b).dZ j t) → ℂ) = c • Pi.single k (1 : ℂ) := by
        ext m; simp [Pi.single_apply]
      rw [hs, map_smul, map_smul, LinearMap.comp_apply, Matrix.mulVecLin_apply, Matrix.mulVec_single_one, ← hcolM k]
      rfl
    intro z
    rw [this]
    rfl
  have hT0 : X.tC cr b j t (cpt Bs.v0.embedding x) = 0 := by
    rw [hlin]
    have : (X.liftMatC cr b j t).mulVec (cpt Bs.v0.embedding x) =
        cpt Bs.v0.embedding ((X.liftMat cr b j t).mulVec x) := by
      rw [← hmap]
      ext l
      simp [cpt, Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum]
    rw [this, hx]
    have h0 : cpt Bs.v0.embedding (0 : Fin (X.dW b j) → K) = 0 := by ext m; simp [cpt]
    rw [h0, map_zero]
  have hjz : X.jL j t (cr.toL X.zs b j t x) = 0 := by
    have hmem : X.jL j t (cr.toL X.zs b j t x) ∈ LinearMap.range (LinearMap.adjoint (X.θ' j t)) :=
      hZ j t x
    refine Formalism.IndefR.Cx.eq_zero_of_range_adjoint (X.θ' j t) hmem ?_
    rw [← htC]
    exact hT0
  have htoL : cr.toL X.zs b j t x = 0 := jL_eq_zero X hK j t _ hjz
  exact hinjL (htoL.trans (map_zero _).symm)
end GlobalTheory.PosScalRed
