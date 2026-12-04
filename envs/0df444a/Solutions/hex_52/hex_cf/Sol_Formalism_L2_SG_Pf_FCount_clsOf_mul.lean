-- Prove2me | solution 1 for Formalism.L2.SG.Pf.FCount.clsOf_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T15:38:38.276487+00:00
-- url     : https://prove2.me/submissions/5aa61969-22f4-4561-a875-5f03ae9b41c9

import Definitions.hex_1c.hex_f8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FiberCount
import Definitions.hex_64.hex_c1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocOrbCut
import Definitions.hex_8d.hex_9a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocOrbSumGlue
import Definitions.hex_8e.hex_f3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FiberCountTh
import Theorems.hex_e9.hex_f0.Thm_Formalism_L2_SG_Pf_FCount_toR_map
import Theorems.hex_bb.hex_b3.Thm_Formalism_L2_SG_Pf_FCount_toR_mul
import Theorems.hex_f7.hex_58.Thm_Formalism_L2_SG_Pf_FCount_toR_eq_one
import Theorems.hex_62.hex_3a.Thm_P2M_Formalism_L2_SG_Pf_FCount_int_mul__dd6bdec05e8f
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_5e.hex_97.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_succ_succ
import Theorems.hex_82.hex_d3.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_succ_zero
import Theorems.hex_7b.hex_30.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_zero_succ
import Theorems.hex_9c.hex_4e.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_zero_zero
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
import Theorems.hex_f6.hex_cf.Thm_Formalism_L2_SG_Pf_PCount_toR_map
import Theorems.hex_15.hex_58.Thm_Formalism_L2_S_locC_Fp
import Theorems.hex_73.hex_76.Thm_Formalism_L2_S_ptEquiv_apply
import Theorems.hex_b3.hex_f3.Thm_Formalism_MainNotions_LeviCoordinates_BData_subst
import Theorems.hex_8e.hex_00.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_Smooth2_congr
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_e8.hex_47.Thm_Formalism_SL_P_SphereChartDerivatives_sn_cast
import Theorems.hex_90.hex_4e.Thm_Formalism_SL_P_SphereChartDerivatives_sn_last
import Theorems.hex_24.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__Tame_Near_congr_94ffc6fcca87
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
import Theorems.hex_7f.hex_a0.Thm_P2M_Formalism_GaloisIrreducibility_BorderedIndexCases_zero_ne_succ__49ef2f236cb8
import Theorems.hex_74.hex_4a.Thm_PI_GGMirBoundW_blkM_cc
import Theorems.hex_d6.hex_25.Thm_PI_GGMirBoundW_blkM_cl
import Theorems.hex_01.hex_76.Thm_PI_GGMirBoundW_blkM_lc
import Theorems.hex_85.hex_fd.Thm_PI_GGMirBoundW_blkM_ll
import Theorems.hex_58.hex_ec.Thm_PI_GGMirBoundW_colM_cc
import Theorems.hex_ce.hex_c8.Thm_PI_GGMirBoundW_colM_cl
import Theorems.hex_2e.hex_eb.Thm_PI_GGMirBoundW_colM_lc
import Theorems.hex_56.hex_4e.Thm_PI_GGMirBoundW_colM_ll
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
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.blk_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_val
attribute [local simp] Formalism.FourierDecayAlt.P.A5x5.mv_apply
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_succ_succ
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_succ_zero
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_zero_succ
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_zero_zero
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.L2.S.locC_Fp
attribute [local simp] Formalism.L2.S.ptEquiv_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Formalism.SL.P.SphereChartDerivatives.sn_cast
attribute [local simp] Formalism.SL.P.SphereChartDerivatives.sn_last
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
attribute [local simp] P2M_Formalism_GaloisIrreducibility_BorderedIndexCases_zero_ne_succ__49ef2f236cb8
attribute [local simp] PI.GGMirBoundW.blkM_cc
attribute [local simp] PI.GGMirBoundW.blkM_cl
attribute [local simp] PI.GGMirBoundW.blkM_lc
attribute [local simp] PI.GGMirBoundW.blkM_ll
attribute [local simp] PI.GGMirBoundW.colM_cc
attribute [local simp] PI.GGMirBoundW.colM_cl
attribute [local simp] PI.GGMirBoundW.colM_lc
attribute [local simp] PI.GGMirBoundW.colM_ll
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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.FCount
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef Formalism.L2.SG.DataCut
  Formalism.L2.SG.LsDatumB Formalism.L2.SG.Pf.PCount
open Classical ValuativeRel
open scoped Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E] (Mp : Loc.Model F E) {m : ℕ}
namespace Formalism.L2.SG.Pf.FCount
theorem _root_.solution (X A Ai B Bi : Matrix (Fin (m + 1)) (Fin (m + 1)) E)
    (hA : ∀ i j, A i j ∈ Mp.R) (hAi : ∀ i j, Ai i j ∈ Mp.R) (hB : ∀ i j, B i j ∈ Mp.R)
    (hBi : ∀ i j, Bi i j ∈ Mp.R) (h1 : A * Ai = 1) (h2 : Ai * A = 1) (h3 : B * Bi = 1) (h4 : Bi * B = 1)
    (hAl : ∀ i, A i (Fin.last m) = if i = Fin.last m then 1 else 0)
    (hBl : ∀ j, Bi (Fin.last m) j = if j = Fin.last m then 1 else 0) :
    clsOf Mp (A * X * B) = clsOf Mp X := by
  have hint : (∀ a b, (A * X * B) a b ∈ Mp.R) ↔ ∀ a b, X a b ∈ Mp.R := by
    constructor
    · intro h
      have e : X = Ai * (A * X * B) * Bi := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h2, Matrix.one_mul, Matrix.mul_assoc, h3, Matrix.mul_one]
      rw [e]
      exact int_mul' Mp (int_mul' Mp hAi h) hBi
    · intro h
      exact int_mul' Mp (int_mul' Mp hA h) hB
  have dA : IsUnit A.det := IsUnit.of_mul_eq_one Ai.det (by rw [← Matrix.det_mul, h1, Matrix.det_one])
  have dB : IsUnit B.det := IsUnit.of_mul_eq_one Bi.det (by rw [← Matrix.det_mul, h3, Matrix.det_one])
  have hdet : IsUnit (A * X * B).det ↔ IsUnit X.det := by
    rw [Matrix.det_mul, Matrix.det_mul, IsUnit.mul_iff, IsUnit.mul_iff]
    tauto
  unfold clsOf
  by_cases hX : (∀ a b, X a b ∈ Mp.R) ∧ IsUnit X.det
  · have hY : (∀ a b, (A * X * B) a b ∈ Mp.R) ∧ IsUnit (A * X * B).det := ⟨hint.2 hX.1, hdet.2 hX.2⟩
    rw [dif_pos hY, dif_pos hX]
    congr 1
    apply Quotient.sound

    set AR := toR Mp A hA
    set AiR := toR Mp Ai hAi
    set BR := toR Mp B hB
    set BiR := toR Mp Bi hBi
    set XR : Matrix (Fin (m + 1)) (Fin (m + 1)) Mp.R := Matrix.of fun a b => ⟨X a b, hX.1 a b⟩
    set YR : Matrix (Fin (m + 1)) (Fin (m + 1)) Mp.R := Matrix.of fun a b => ⟨(A * X * B) a b, hY.1 a b⟩
    have hXR : XR = toR Mp X hX.1 := rfl
    have hYR : YR = AR * XR * BR := by
      rw [show YR = toR Mp (A * X * B) hY.1 from rfl, hXR,
        toR_mul Mp (A * X) B (int_mul' Mp hA hX.1) hB hY.1, toR_mul Mp A X hA hX.1 (int_mul' Mp hA hX.1)]
    have h1R : AR * AiR = 1 := by
      rw [← toR_mul Mp A Ai hA hAi (int_mul' Mp hA hAi)]
      exact toR_eq_one Mp _ _ h1
    have h2R : AiR * AR = 1 := by
      rw [← toR_mul Mp Ai A hAi hA (int_mul' Mp hAi hA)]
      exact toR_eq_one Mp _ _ h2
    have h3R : BR * BiR = 1 := by
      rw [← toR_mul Mp B Bi hB hBi (int_mul' Mp hB hBi)]
      exact toR_eq_one Mp _ _ h3
    let f : (Fin (m + 1) → Mp.R) ≃ₗ[Mp.R] (Fin (m + 1) → Mp.R) :=
      LinearEquiv.ofLinear AiR.mulVecLin AR.mulVecLin
        (by rw [← Matrix.mulVecLin_mul, h2R, Matrix.mulVecLin_one])
        (by rw [← Matrix.mulVecLin_mul, h1R, Matrix.mulVecLin_one])
    have hsurjB : LinearMap.range BR.mulVecLin = ⊤ := by
      rw [LinearMap.range_eq_top]
      intro v
      refine ⟨BiR.mulVecLin v, ?_⟩
      rw [← LinearMap.comp_apply, ← Matrix.mulVecLin_mul, h3R, Matrix.mulVecLin_one, LinearMap.id_apply]
    have hmap : (LinearMap.range YR.mulVecLin).map (f : (Fin (m + 1) → Mp.R) →ₗ[Mp.R] (Fin (m + 1) → Mp.R)) =
        LinearMap.range XR.mulVecLin := by
      have hf : (f : (Fin (m + 1) → Mp.R) →ₗ[Mp.R] (Fin (m + 1) → Mp.R)) = AiR.mulVecLin := rfl
      rw [hf, ← LinearMap.range_comp, ← Matrix.mulVecLin_mul, hYR, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h2R,
        Matrix.one_mul, Matrix.mulVecLin_mul, LinearMap.range_comp_of_range_eq_top _ hsurjB]
    have hAil : ∀ i, Ai i (Fin.last m) = if i = Fin.last m then 1 else 0 := by
      intro i
      have e := congrFun (congrFun h2 i) (Fin.last m)
      rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.last m)] at e
      · rw [hAl, if_pos rfl, mul_one] at e
        rw [e, Matrix.one_apply]
      · intro k _ hk
        rw [hAl, if_neg hk, mul_zero]
      · intro h
        exact absurd (Finset.mem_univ _) h
    have hinv : (A * X * B)⁻¹ = Bi * X⁻¹ * Ai := by
      rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.inv_eq_right_inv h3, Matrix.inv_eq_right_inv h1,
        Matrix.mul_assoc]
    refine ⟨⟨Submodule.Quotient.equiv _ _ f hmap, ?_, ?_⟩⟩
    · show Submodule.Quotient.mk (f (Pi.single (Fin.last m) 1)) = Submodule.Quotient.mk (Pi.single (Fin.last m) 1)
      congr 1
      funext i
      apply Subtype.ext
      show ((AiR *ᵥ Pi.single (Fin.last m) 1) i : E) = ((Pi.single (Fin.last m) (1 : Mp.R) : Fin (m + 1) → Mp.R) i : E)
      rw [Matrix.mulVec_single_one]
      show Ai i (Fin.last m) = _
      rw [hAil]
      by_cases hi : i = Fin.last m
      · subst hi
        simp
      · rw [if_neg hi, Pi.single_eq_of_ne hi]
        rfl
    · intro v
      induction v using Submodule.Quotient.induction_on with
      | H x =>
        show Mp.lam _ (Submodule.Quotient.mk (f x)) = Mp.lam _ (Submodule.Quotient.mk x)
        simp only [Loc.Model.lam, Submodule.liftQ_apply, Loc.Model.lamRaw, LinearMap.coe_comp,
          Function.comp_apply, Submodule.mkQ_apply, LinearMap.proj_apply, LinearMap.restrictScalars_apply,
          Matrix.mulVecLin_apply]
        congr 1
        have hfx : ((Algebra.linearMap Mp.R E).compLeft (Fin (m + 1))) (f x) =
            Ai *ᵥ ((Algebra.linearMap Mp.R E).compLeft (Fin (m + 1))) x := by
          funext i
          show ((AiR *ᵥ x) i : E) = (Ai *ᵥ (fun j => (x j : E))) i
          rw [← toR_map Mp Ai hAi]
          exact RingHom.map_mulVec Mp.R.subtype AiR x i
        have hXm : (Matrix.of fun a b => (⟨X a b, hX.1 a b⟩ : Mp.R)).map Mp.R.subtype = X := rfl
        have hYm : (Matrix.of fun a b => (⟨(A * X * B) a b, hY.1 a b⟩ : Mp.R)).map Mp.R.subtype = A * X * B := rfl
        have hBv : ∀ y : Fin (m + 1) → E, (Bi *ᵥ y) (Fin.last m) = y (Fin.last m) := by
          intro y
          rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (Fin.last m)]
          · rw [hBl, if_pos rfl, one_mul]
          · intro k _ hk
            rw [hBl, if_neg hk, zero_mul]
          · intro h
            exact absurd (Finset.mem_univ _) h
        rw [hXm, hYm, hfx, hinv, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hBv]
  · have hY : ¬ ((∀ a b, (A * X * B) a b ∈ Mp.R) ∧ IsUnit (A * X * B).det) :=
      fun h => hX ⟨hint.1 h.1, hdet.1 h.2⟩
    rw [dif_neg hY, dif_neg hX]
end Formalism.L2.SG.Pf.FCount
