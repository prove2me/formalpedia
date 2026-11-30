-- Prove2me | solution 1 for Formalism.L2.SG.LocalCountModules.UnitaryGroupMassFormula.LocCntUG.mem_X_ofU
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T21:45:36.313622+00:00
-- url     : https://prove2.me/submissions/f253bced-0409-4a98-8ea5-059f4fc745e6

import Definitions.hex_50.hex_e6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_SharpSpanCounting_OmPMemSpan
import Definitions.hex_11.hex_41.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_UnitShiftSplitting_DecompU
import Theorems.hex_de.hex_aa.Thm_P2M_Formalism_L2_SG_LocalCountModules_UnitaryGroupMassFormula_LocCntUG_h_om__f_U_8680b0f3bb2e
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_39.hex_c9.Thm_Formalism_L2_SG_LocalCountModules_LocCntCommon_adj_last
import Theorems.hex_a6.hex_16.Thm_Formalism_L2_SG_LocalCountModules_LocCntCommon_dl_full
import Theorems.hex_86.hex_fe.Thm_Formalism_L2_SG_LocalCountModules_LocCntCommon_h_sum_right
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_27.hex_42.Thm_P2M_Formalism_L2_SG_LocalCountModules_LocCntCommon_h_om__f_4f4ef22298a3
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
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.blk_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_val
attribute [local simp] Formalism.FourierDecayAlt.P.A5x5.mv_apply
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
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
open ValuativeRel Formalism.MainNotions.S.Loc Formalism.L2.SG.LsDatumA Formalism.L2.SG.LocalCountModules.LocCntCommon
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LocalCountModules Formalism.L2.SG.LocalCountModules.UnitaryGroupMassFormula Formalism.L2.SG.LocalCountModules.UnitaryGroupMassFormula.LocCntUG
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {V : Type} [AddCommGroup V] [Module E V] (H : HermSp M V)
variable {r : ℕ}
namespace Formalism.L2.SG.LocalCountModules.UnitaryGroupMassFormula.LocCntUG
theorem _root_.solution (f f' : Fin (r + 1) → V) (T T' : F) (hF : Formalism.MainNotions.ThinScalesBound.FrameK H f T)
    (hF' : Formalism.MainNotions.ThinScalesBound.FrameK H f' T') (hD : IsUnit (H.Dl f f' (r + 1)))
    (hG : IsUnit (H.Dl f f' (r + 1) * M.L.cj (H.Dl f f' (r + 1)) -
      algebraMap F E (T * T') * (H.Dl f f' r * M.L.cj (H.Dl f f' r))))
    (v : V) (hv : v ∈ Submodule.span E (Set.range (Sum.elim f f')))
    (h1 : ∀ a, H.h v (f a) = 0) (h2 : H.h (H.om' f f') v = 0) : v ∈ H.X f := by
  classical
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun E).mp hv
  have hvxy : v = (∑ a, c (Sum.inl a) • f a) + ∑ b, c (Sum.inr b) • f' b := by
    rw [← hc, Fintype.sum_sum_type]
    rfl
  rw [hvxy] at h1 h2
  rw [hvxy]
  have key1 : ∀ a, Matrix.mulVec (H.Zhat f f') (fun b => c (Sum.inr b)) a =
      if a = Fin.last r then algebraMap F E T * c (Sum.inl (Fin.last r)) else 0 := by
    intro a
    have h := h1 a
    rw [HermSp.h_add_left, h_sum_left, h_sum_left] at h
    have hs : ∑ i, c (Sum.inl i) * H.h (f i) (f a) =
        if a = Fin.last r then c (Sum.inl (Fin.last r)) * -algebraMap F E T else 0 := by
      split_ifs with ha
      · subst ha
        rw [Finset.sum_eq_single (Fin.last r)]
        · rw [hF.2]
        · intro i _ hi
          rw [hF.1 i (Fin.last r) (Or.inl hi), mul_zero]
        · intro h'
          exact absurd (Finset.mem_univ _) h'
      · apply Finset.sum_eq_zero
        intro i _
        rw [hF.1 i a (Or.inr ha), mul_zero]
    have hw : Matrix.mulVec (H.Zhat f f') (fun b => c (Sum.inr b)) a =
        ∑ b, c (Sum.inr b) * H.h (f' b) (f a) := by
      simp only [Matrix.mulVec, dotProduct, HermSp.Zhat, Matrix.of_apply]
      exact Finset.sum_congr rfl (fun b _ => mul_comm _ _)
    rw [hw]
    rw [hs] at h
    split_ifs with ha
    · rw [if_pos ha] at h
      linear_combination h
    · rw [if_neg ha, zero_add] at h
      exact h
  have key2 : ∀ b, H.Dl f f' (r + 1) * c (Sum.inr b) =
      (H.Zhat f f').adjugate b (Fin.last r) * (algebraMap F E T * c (Sum.inl (Fin.last r))) := by
    intro b
    have hm : Matrix.mulVec (H.Zhat f f').adjugate (Matrix.mulVec (H.Zhat f f') (fun b => c (Sum.inr b))) =
        H.Dl f f' (r + 1) • (fun b => c (Sum.inr b)) := by
      rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec, dl_full]
    have hb := congrFun hm b
    rw [funext key1] at hb
    rw [Pi.smul_apply, smul_eq_mul] at hb
    rw [← hb]
    simp [Matrix.mulVec, dotProduct]
  have hxl : c (Sum.inl (Fin.last r)) = 0 := by
    rw [h_add_right, h_sum_right, h_sum_right] at h2
    have s1 : ∑ a, M.L.cj (c (Sum.inl a)) * H.h (H.om' f f') (f a) =
        M.L.cj (c (Sum.inl (Fin.last r))) * H.Dl f f' (r + 1) := by
      rw [Finset.sum_eq_single (Fin.last r)]
      · rw [h_om'_f, if_pos rfl, dl_full]
      · intro i _ hi
        rw [h_om'_f, if_neg hi, mul_zero]
      · intro h'
        exact absurd (Finset.mem_univ _) h'
    have s2 : ∑ b, M.L.cj (c (Sum.inr b)) * H.h (H.om' f f') (f' b) =
        M.L.cj (c (Sum.inr (Fin.last r))) * (-algebraMap F E T' * H.Dl f f' r) := by
      rw [Finset.sum_eq_single (Fin.last r)]
      · rw [h_om'_f'U H f f' T' hF', if_pos rfl]
      · intro i _ hi
        rw [h_om'_f'U H f f' T' hF', if_neg hi, mul_zero]
      · intro h'
        exact absurd (Finset.mem_univ _) h'
    rw [s1, s2] at h2
    have k := key2 (Fin.last r)
    rw [adj_last] at k
    have kc := congrArg M.L.cj k
    rw [map_mul, map_mul, map_mul, AlgEquiv.commutes] at kc
    rw [map_mul] at hG
    have hX : M.L.cj (c (Sum.inl (Fin.last r))) *
        (H.Dl f f' (r + 1) * M.L.cj (H.Dl f f' (r + 1)) -
          algebraMap F E T * algebraMap F E T' * (H.Dl f f' r * M.L.cj (H.Dl f f' r))) = 0 := by
      linear_combination M.L.cj (H.Dl f f' (r + 1)) * h2 + (algebraMap F E T' * H.Dl f f' r) * kc
    have hX0 := hG.mul_left_eq_zero.mp hX
    have := congrArg M.L.cj hX0
    rwa [M.L.cj_cj, map_zero] at this
  have hy : ∀ b, c (Sum.inr b) = 0 := by
    intro b
    have k := key2 b
    rw [hxl, mul_zero, mul_zero] at k
    exact hD.mul_right_eq_zero.mp k
  have hy0 : ∑ b, c (Sum.inr b) • f' b = 0 := by
    apply Finset.sum_eq_zero
    intro b _
    rw [hy b, zero_smul]
  rw [hy0, add_zero, Fin.sum_univ_castSucc, hxl, zero_smul, add_zero]
  apply Submodule.sum_mem
  intro i _
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
end Formalism.L2.SG.LocalCountModules.UnitaryGroupMassFormula.LocCntUG
