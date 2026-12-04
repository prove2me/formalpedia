-- Prove2me | solution 1 for GlobalTheory.LocBaseRel.frame_ex
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T10:21:11.476684+00:00
-- url     : https://prove2.me/submissions/3ab0c67c-7d7d-4bb6-aa70-3d96d8b0a8af

import Mathlib
import Definitions.hex_c4.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_AtBase
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_62.hex_1a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocalDiscriminantIsUnit
import Definitions.hex_eb.hex_c7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocalSplitTypeMixedSecond
import Definitions.hex_6b.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianFramePairRelevantOfPoint
import Definitions.hex_69.hex_67.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalisedBaseFramesRationalPointIsPoint
import Definitions.hex_9b.hex_21.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalisedBaseFramesRelevantPair
import Theorems.hex_3d.hex_70.Thm_Formalism_BasicNotions_SkeletonIndexLemmas_h_smul_left
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_fa.hex_89.Thm_Formalism_HermitianLattices_Ext_L3_FiniteUnitaryColumns_cj_cj
import Theorems.hex_b9.hex_83.Thm_Formalism_HermitianLattices_Ext_L3_FiniteUnitaryColumns_emb_succ_succ
import Theorems.hex_22.hex_a2.Thm_Formalism_HermitianLattices_Ext_L3_FiniteUnitaryColumns_emb_succ_zero
import Theorems.hex_be.hex_24.Thm_Formalism_HermitianLattices_Ext_L3_FiniteUnitaryColumns_emb_zero_succ
import Theorems.hex_92.hex_dd.Thm_Formalism_HermitianLattices_Ext_L3_FiniteUnitaryColumns_emb_zero_zero
import Theorems.hex_0f.hex_1a.Thm_Formalism_L2_Col_SameAt_trans
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_98.hex_6e.Thm_Formalism_L2_SG_Pf_LocFacts_isUnit_localConstant
import Theorems.hex_15.hex_58.Thm_Formalism_L2_S_locC_Fp
import Theorems.hex_73.hex_76.Thm_Formalism_L2_S_ptEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_16.hex_39.Thm_GlobalTheory_LocDual_frameD_exists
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
import Theorems.hex_a0.hex_e8.Thm_PI_UnitaryGroupMassFormula_FlagGramNonneg_herm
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
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.HermitianLattices.Ext.L3.FiniteUnitaryColumns.emb_succ_succ
attribute [local simp] Formalism.HermitianLattices.Ext.L3.FiniteUnitaryColumns.emb_succ_zero
attribute [local simp] Formalism.HermitianLattices.Ext.L3.FiniteUnitaryColumns.emb_zero_succ
attribute [local simp] Formalism.HermitianLattices.Ext.L3.FiniteUnitaryColumns.emb_zero_zero
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.L2.S.locC_Fp
attribute [local simp] Formalism.L2.S.ptEquiv_apply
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


section
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermLoc Formalism.L2.SG.TermDef GlobalTheory.LocOver
open scoped Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.LocBaseRel
variable {D : D7}
private theorem hs_lemma (Z : LocDat D) (p : PlF D) (a b : (D.s.atP p).Ep) (x y : (VS D).V) :
    (locH Z p).h (a • baseChange₂ D p x) (b • baseChange₂ D p y) =
      a * (Z.M p).L.cj b * (D.s.atP p).ιE (brS (VS D) x y) := by
  have e1 : (locH Z p).h (baseChange₂ D p x) (baseChange₂ D p y) = (D.s.atP p).ιE (brS (VS D) x y) :=
    baseChangeAt_form Z.M p (Z.hcj p) x y
  rw [(locH Z p).h_smul_left, (locH Z p).h_herm (b • baseChange₂ D p y) (baseChange₂ D p x),
    (locH Z p).h_smul_left, (locH Z p).h_herm (baseChange₂ D p x) (baseChange₂ D p y), map_mul,
    (Z.M p).L.cj_cj, e1]
  ring
end GlobalTheory.LocBaseRel
namespace GlobalTheory.LocBaseRel
open ValuativeRel
variable {D : D7}
end GlobalTheory.LocBaseRel
namespace GlobalTheory.LocBaseRel
variable {D : D7}
private theorem exists_dual_family_of_flag {r : ℕ} {T : D.host.E} (F : FlagG (VS D) r T) :
    ∃ y : Fin r → (VS D).V, ∀ i j, brS (VS D) (F.e i) (y j) = if i = j then 1 else 0 := by
  let Ψ : (VS D).V →ₗ[D.host.E] (Fin r → D.host.E) := LinearMap.pi (fun i => (VS D).hT (F.e i))
  have hΨ : ∀ y i, Ψ y i = (VS D).hT (F.e i) y := fun _ _ => rfl
  have hsurj : Function.Surjective Ψ := by
    rw [← LinearMap.range_eq_top]
    by_contra hne
    obtain ⟨φ, hφ0, hφ⟩ := (LinearMap.range Ψ).exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr hne)
    apply hφ0
    have hsum : ∀ v : Fin r → D.host.E, φ v = ∑ i, v i * φ (fun j => if i = j then 1 else 0) := by
      intro v
      rw [LinearMap.pi_apply_eq_sum_univ φ v]
      simp only [smul_eq_mul]
    have hz : ∀ y, ∑ i, (VS D).hT (F.e i) y * φ (fun j => if i = j then 1 else 0) = 0 := by
      intro y
      have h := hφ (LinearMap.mem_range_self Ψ y)
      rw [LinearMap.mem_ker, hsum] at h
      simpa only [hΨ] using h
    have hx : ∀ y, (VS D).hT (∑ i, star (φ (fun j => if i = j then 1 else 0)) • F.e i) y = 0 := by
      intro y
      rw [map_sum, LinearMap.sum_apply]
      refine (Finset.sum_congr rfl (fun i _ => ?_)).trans (hz y)
      rw [LinearMap.map_smulₛₗ, LinearMap.smul_apply, starRingEnd_apply, star_star, smul_eq_mul, mul_comm]
    have hx0 := (VS D).nondeg.1 _ hx
    have hc : ∀ i, φ (fun j => if i = j then 1 else 0) = 0 := by
      intro i
      have h := Fintype.linearIndependent_iff.mp F.e_indep _ hx0 i
      simpa using h
    refine LinearMap.ext fun v => ?_
    rw [hsum]
    simp [hc]
  choose y hy using fun j => hsurj (fun i => if i = j then (1 : D.host.E) else 0)
  refine ⟨y, fun i j => ?_⟩
  have h1 : (VS D).hT (F.e i) (y j) = if i = j then 1 else 0 := by
    rw [← hΨ, hy j]
  have h2 := LinearMap.isSymm_def.mp (VS D).herm (F.e i) (y j)
  rw [brS, ← h2, h1, starRingEnd_apply]
  split_ifs <;> simp
end GlobalTheory.LocBaseRel
end
end

set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermLoc Formalism.L2.SG.TermDef GlobalTheory.LocOver
open scoped Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.LocBaseRel
variable {D : D7}
namespace GlobalTheory.LocBaseRel
theorem _root_.solution (Z : LocDat D) (p : PlF D) (n : ℕ) (_hn : n ≠ 0) (F : LFlag (VS D) D.R.rS ((n : ℕ) : D.host.E)) :
    ∃ Fr : Formalism.MainNotions.S.LocNG.FrameD (locH Z p) D.R.rS, Fr.f = scaled Z p (frame F) ∧ Fr.T = (n : (D.s.atP p).Fp) := by
  have hU : ∀ a, IsUnit (frFac Z.δ p a) := by
    intro a
    exact ((Formalism.L2.SG.Pf.LocFacts.isUnit_localConstant p Z).pow (D.R.rS - a.val)).ringInverse
  have hlast : frFac Z.δ p (Fin.last D.R.rS) = 1 := by simp [frFac]
  have hsym : ∀ x y : (VS D).V, (VS D).hT y x = star ((VS D).hT x y) := by
    intro x y
    rw [← LinearMap.isSymm_def.mp (VS D).herm x y, starRingEnd_apply]
  obtain ⟨y, hy⟩ := exists_dual_family_of_flag F.fl
  have := (D.s.atP p).char0
  refine GlobalTheory.LocDual.frameD_exists (Z.M p) (Z.agree p).1 (locH Z p) D.R.rS (scaled Z p (frame F))
    (n : (D.s.atP p).Fp) (by exact_mod_cast _hn) ?_ ?_ ?_
  · intro a b hab
    simp only [scaled]
    rw [hs_lemma]
    have h0 : brS (VS D) (frame F a) (frame F b) = 0 := by
      simp only [frame, FlagG.fvec, brS]
      rcases Fin.eq_castSucc_or_eq_last a with ⟨a', rfl⟩ | rfl <;>
        rcases Fin.eq_castSucc_or_eq_last b with ⟨b', rfl⟩ | rfl
      · simp only [Fin.snoc_castSucc]
        exact F.fl.e_iso b' a'
      · simp only [Fin.snoc_castSucc, Fin.snoc_last]
        rw [hsym, F.fl.z_orth a', star_zero]
      · simp only [Fin.snoc_castSucc, Fin.snoc_last]
        exact F.fl.z_orth b'
      · simp at hab
    rw [h0, map_zero, mul_zero]
  · simp only [scaled]
    rw [hs_lemma, hlast, map_one, one_mul, one_mul]
    simp only [frame, FlagG.fvec, brS, Fin.snoc_last]
    rw [F.fl.z_norm, map_neg, map_natCast, map_natCast]
  · refine ⟨fun j => (Z.M p).L.cj (Ring.inverse (frFac Z.δ p j.castSucc)) • baseChange₂ D p (y j), fun i j => ?_⟩
    simp only [scaled]
    rw [hs_lemma, (Z.M p).L.cj_cj]
    have hf : frame F i.castSucc = F.fl.e i := by
      simp only [frame, FlagG.fvec, Fin.snoc_castSucc]
    rw [hf, hy]
    split_ifs with h
    · subst h
      rw [map_one, mul_one]
      exact Ring.mul_inverse_cancel _ (hU _)
    · rw [map_zero, mul_zero]
end GlobalTheory.LocBaseRel
