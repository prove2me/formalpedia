-- Prove2me | solution 1 for UpperTheory.N.tbK_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T18:25:55.761703+00:00
-- url     : https://prove2.me/submissions/960cb861-b191-4817-b946-888edb44f5dc

import Mathlib
import Definitions.hex_b6.hex_bd.Def_Formalism_SharpRestriction_LevelLetterCocycles_EmbeddingTypeJumps
import Definitions.hex_80.hex_ca.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_CrysOnCond
import Definitions.hex_c9.hex_6d.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NDLocE
import Definitions.hex_ef.hex_1d.Def_Development_AutomorphicArithmetic_ResidueCharacters_LocNum
import Definitions.hex_f2.hex_52.Def_Development_AutomorphicArithmetic_ResidueCharacters_LocRes
import Definitions.hex_74.hex_65.Def_Development_AutomorphicArithmetic_ResidueCharacters_TransferMemBlochKatoCocycles
import Definitions.hex_b1.hex_fb.Def_Development_AutomorphicArithmetic_ResidueCharacters_TbTop
import Definitions.hex_50.hex_a8.Def_Development_AutomorphicArithmetic_ResidueCharacters_TwistDef
import Definitions.hex_82.hex_f0.Def_Development_AutomorphicArithmetic_ResidueCharacters_TbKOf
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_c7.hex_1a.Thm_Formalism_MainNotions_N_Br_PD_p
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_69.hex_27.Thm_GlobalTheory_InducedSectionsSpanStatement_inclusion_GK_index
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
import Theorems.hex_9e.hex_06.Thm_UpperTheory_N_CorD_index_smul_mem
import Theorems.hex_cf.hex_37.Thm_UpperTheory_N_LocNum_exists_up
import Theorems.hex_4f.hex_8d.Thm_UpperTheory_N_LocRes_pow_val_smul_mem
import Theorems.hex_f6.hex_a4.Thm_UpperTheory_N_LocRes_res_crys
import Theorems.hex_2d.hex_ba.Thm_UpperTheory_N_TBLoc_eps_lat
import Theorems.hex_e9.hex_87.Thm_UpperTheory_N_TBLoc_tbe_clauses
import Theorems.hex_21.hex_ea.Thm_UpperTheory_N_tb_top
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
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations
open UpperTheory UpperTheory.N
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000
namespace UpperTheory.N
theorem _root_.solution (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (l : ℕ) [Fact l.Prime]
    (h4 : LocalSituation.Conclusion4 D HW F) (hCo : CrysOnCond D HW F)
    (hW : ∀ (K : FinExt l) (s : ℕ) (LL : FinExt l) (h : Good K s LL),
      EmbeddingTypeJumps.WachHypothesisLocal (LocalSituation.sit D.loc HW l (D.locA l) K s LL h) ((F l).E K s LL h).tie)
    (hE : ∀ K LL : FinExt l, TwistK.TBe ((D.loc l).PD K) ↥LL.1 ↥(OL LL) (IK K))
    (hres : ElementDenominator.CrystallineRestrictionToExtension D.loc)
    (hF : ∀ K LL : FinExt l, TruncatedSeriesCountingIdentities.FontaineAt ((D.loc l).PD K) ↥LL.1 ↥(OL LL)) : TBK (D.loc l) := by
  intro N h n t K LL hC ht J U hn hb hJ
  refine ⟨?_, ?_⟩
  · intro Vy _ _ _ _ _ _ _ _ _ _ _ ρy Ly hcy hcrys hjmp p hp hint e₀ he₀ hpe e he Ve _ _ _ _ _ _ _ _ _ _ _ ρe Le hce hMat φ hφ
    obtain ⟨K', hKK, hg, hKs, hnor, hidx⟩ := LocNum.exists_up hC
    have hle : GK K' ≤ GK K := GK_le hKK
    have hε := TBLoc.eps_lat ((D.loc l).PD K) (O := ↥(OL LL)) Le.T e hMat
    let Yt : LocLat ↥(GK K) ℚ_[l] ↥LL.1 ↥(OL LL) := { V := Vy, ρ := ρy, cont := hcy, L := Ly }
    let VeL : LocLat ↥(GK K) ℚ_[l] ↥LL.1 ↥(OL LL) := { V := Ve, ρ := ρe, cont := hce, L := Le }
    obtain ⟨r1, j1⟩ := LocRes.res_crys D.loc hres hF hKK hle Yt hcrys
    have hχ : ∀ (g : ↥(GK K')) x, (LocRes.res hle VeL).ρ g x =
        ((algebraMap ℚ_[l] ↥LL.1 (((D.loc l).PD K').χ g : ℚ_[l]))⁻¹) ^ e • x := fun g x => by
      rw [(D.loc l).PD_χ]
      have := hε.2 (Subgroup.inclusion hle g) x
      rw [(D.loc l).PD_χ] at this
      exact this
    obtain ⟨c, hcle, key⟩ := tb_top D HW F l h4 hCo hW hF N h n t e _ K' LL hg hKs U hn hb he ht hidx
      (LocRes.res hle Yt) (LocRes.res hle VeL) r1 (fun τ a ha => hJ _ (hjmp _ a ((j1 τ a).1 ha))) p
      (fun g v => hp _ v) hint e₀ he₀ hpe hε.1 hχ φ (fun g y hy hy0 => hφ _ y hy hy0)
    haveI := K.2
    haveI := K'.2
    have hix := GlobalTheory.InducedSectionsSpanStatement.inclusion_GK_index K' K hle
    have hpos : 0 < Module.finrank ℚ_[l] ↥K'.1 := Module.finrank_pos
    have hpos' : 0 < Module.finrank ℚ_[l] ↥K.1 := Module.finrank_pos
    have hgi : Module.finrank ℚ_[l] ↥K'.1 / Module.finrank ℚ_[l] ↥K.1 = (Subgroup.inclusion hle).range.index := by
      rw [← hix, Nat.mul_div_cancel _ hpos']
    have hi0 : (Subgroup.inclusion hle).range.index ≠ 0 := fun h => by rw [h, zero_mul] at hix; omega
    haveI : (Subgroup.inclusion hle).range.FiniteIndex := ⟨hi0⟩
    have hcoc : ∀ a b, φ (ρy (a * b) e₀ - e₀) = φ (ρy a e₀ - e₀) + actD Le a (φ (ρy b e₀ - e₀)) := fun a b => by
      rw [← hφ a _ (Ly.T.sub_mem (Ly.stable b e₀ he₀) he₀) (by rw [map_sub, hp, sub_self]), ← map_add, map_sub, map_mul]
      congr 1
      simp
    have hcor := CorD.index_smul_mem ((D.loc l).PD K') ((D.loc l).PD K) (Subgroup.inclusion hle)
      (continuous_subtype_val.subtype_mk _) (Topology.IsEmbedding.inclusion hle)
      (by rw [Subgroup.inclusion_range]
          exact (IntermediateField.fixingSubgroup_isOpen K'.1).preimage continuous_subtype_val)
      (fun g b => by rw [(D.loc l).PD_actB, (D.loc l).PD_actB]; rfl) VeL
      (((l : ↥(OL LL)) ^ c) • fun g => φ (ρy g e₀ - e₀))
      (fun a b => by
        show ((l : ↥(OL LL)) ^ c) • φ (ρy (a * b) e₀ - e₀) =
          ((l : ↥(OL LL)) ^ c) • φ (ρy a e₀ - e₀) + actD Le a (((l : ↥(OL LL)) ^ c) • φ (ρy b e₀ - e₀))
        rw [hcoc, smul_add, map_smul])
      key
    have hfin := LocRes.pow_val_smul_mem LL _ hi0 hcor
    rw [hgi] at hcle
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hcle
    rw [(D.loc l).PD_p, hd, pow_add, mul_comm, mul_smul, pow_add, mul_comm, mul_smul]
    exact Submodule.smul_mem _ _ hfin
  · intro e he Ve _ _ _ _ _ _ _ _ _ _ _ ρe Le hce hMat
    have hε := TBLoc.eps_lat ((D.loc l).PD K) (O := ↥(OL LL)) Le.T e hMat
    let VeL : LocLat ↥(GK K) ℚ_[l] ↥LL.1 ↥(OL LL) := { V := Ve, ρ := ρe, cont := hce, L := Le }
    have hT := hE K LL e VeL hε.1 hε.2
    exact TBLoc.tbe_clauses ((D.loc l).PD K) Le _ _ rfl e _ hT.2.1 hT.2.2 (hT.1 _)
end UpperTheory.N
