-- Prove2me | solution 1 for PositivityTheory.KCo.step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T13:35:19.473593+00:00
-- url     : https://prove2.me/submissions/62eacc6a-3e66-4dee-89d7-3359269f53bf

import Definitions.hex_e6.hex_f0.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_RightOnto
import Definitions.hex_2b.hex_21.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_PfSurj
import Theorems.hex_b6.hex_3f.Thm_PositivityTheory_KCo_avg_inv
import Theorems.hex_97.hex_99.Thm_PositivityTheory_KCo_avg_off
import Theorems.hex_3f.hex_d5.Thm_PositivityTheory_KCo_avg_zero
import Theorems.hex_d2.hex_dc.Thm_PositivityTheory_KCo_bx_finite
import Theorems.hex_64.hex_d7.Thm_PositivityTheory_KCo_bx_large
import Theorems.hex_43.hex_61.Thm_PositivityTheory_KCo_mv_row
import Theorems.hex_7e.hex_d5.Thm_PositivityTheory_KCo_mv_mv
import Theorems.hex_15.hex_ef.Thm_PositivityTheory_KCo_mv_aug
import Theorems.hex_08.hex_7e.Thm_PositivityTheory_KCo_sum_aug
import Theorems.hex_30.hex_fe.Thm_PositivityTheory_KCo_exists_inv
import Theorems.hex_fd.hex_62.Thm_PositivityTheory_KCo_exists_bound
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_9c.hex_35.Thm_GlobalTheory_LFun_val_inv
import Theorems.hex_58.hex_cd.Thm_GlobalTheory_LFun_val_mul
import Theorems.hex_c0.hex_3a.Thm_GlobalTheory_LFun_val_one
import Theorems.hex_29.hex_89.Thm_GlobalTheory_LGrp_checkFun_apply
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_LGrp_checkFun_checkFun
import Theorems.hex_d1.hex_ea.Thm_GlobalTheory_LGrp_lFactor_singleton
import Theorems.hex_66.hex_1f.Thm_GlobalTheory_LGrp_lFactor_zero
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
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
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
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
attribute [local simp] GlobalTheory.LocalLattice.hermPairing_apply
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
noncomputable section
open PositivityTheory PositivityTheory.KCo
open GlobalTheory.WeilM GlobalTheory.SplitFlip Matrix ValuativeRel Topology
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {n d : ℕ} (S : Finset (Fin n)) (i : Fin n)
variable {S i}
namespace PositivityTheory.KCo
theorem _root_.solution (hi : i ∉ S) {ν α : kˣ →* ℂˣ} (hν : USm ν) (h1 : ν ≠ 1) {Φ : Matrix (Fin n) (Fin d) k → ℂ}
    (hΦ : Φ ∈ SB (Matrix (Fin n) (Fin d) k)) (h0 : ∀ Y : Matrix (Fin n) (Fin d) k, ¬ LinearIndepOn k Y S → Φ Y = 0) :
    ∃ Ψ ∈ SB (Matrix (Fin n) (Fin d) k), (∀ Y : Matrix (Fin n) (Fin d) k, ¬ LinearIndepOn k Y (insert i S : Finset _) → Ψ Y = 0) ∧ Φ - Ψ ∈ aug n d ν α := by
  obtain ⟨x, hx, hx1⟩ : ∃ x : kˣ, ν x ≠ 1 ∧ valuation k (x : k) ≤ 1 := by
    obtain ⟨x, hx⟩ := DFunLike.ne_iff.1 h1
    rcases le_total (valuation k (x : k)) 1 with h | h
    · exact ⟨x, hx, h⟩
    · exact ⟨x⁻¹, by simpa using hx, by simpa using inv_le_one_of_one_le₀ h⟩
  obtain ⟨c₀, hc₀, hinv⟩ := exists_inv hi hΦ
  have hK : IsCompact (Function.support Φ) := hΦ.2.isCompact.of_isClosed_subset
    (hΦ.1.isOpen_fiber 0).isClosed_compl (subset_tsupport _)
  obtain ⟨L, hL, hLb⟩ := exists_bound (i := i) hK fun Y hY => by_contra fun h => hY (h0 Y h)
  obtain ⟨c, hc, hLc⟩ := bx_large hL
  have := bx_finite (S := S) c hc₀
  have := bx_finite (S := S) ((x⁻¹ : kˣ) * c) hc
  have := Fintype.ofFinite (bx S c ⧸ (bx S c₀).addSubgroupOf (bx S c))
  have := Fintype.ofFinite (bx S ((x⁻¹ : kˣ) * c) ⧸ (bx S c).addSubgroupOf (bx S ((x⁻¹ : kˣ) * c)))
  obtain ⟨s1, a1⟩ := sum_aug hi ν α (fun q : bx S c ⧸ (bx S c₀).addSubgroupOf (bx S c) => (q.out : S → k)) hΦ
  set Φ₁ := fun Y => ∑ q : bx S c ⧸ (bx S c₀).addSubgroupOf (bx S c), Φ (mv S i 1 (q.out : S → k) Y) with hΦ₁
  obtain ⟨s2, a2⟩ := sum_aug hi ν α
    (fun q : bx S ((x⁻¹ : kˣ) * c) ⧸ (bx S c).addSubgroupOf (bx S ((x⁻¹ : kˣ) * c)) => (q.out : S → k)) s1
  obtain ⟨s3, a3⟩ := mv_aug hi ν α x 0 s1
  set N₁ : ℂ := ((Fintype.card (bx S c ⧸ (bx S c₀).addSubgroupOf (bx S c)) : ℕ) : ℂ) with hN₁
  set N₂ : ℕ := Fintype.card (bx S ((x⁻¹ : kˣ) * c) ⧸ (bx S c).addSubgroupOf (bx S ((x⁻¹ : kˣ) * c))) with hN₂
  set z : ℂ := (ν x : ℂ) * apow x ((d : ℂ) / 2) with hz
  have n1 : N₁ ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have n2 : z * N₂ - 1 ≠ 0 := fun e => hx (by
    have hp : 0 ≤ GlobalTheory.SplitWeil.nabs k x := NNReal.coe_nonneg _
    have e1 : apow x ((d : ℂ) / 2) = ((GlobalTheory.SplitWeil.nabs k x ^ ((d : ℝ) / 2) : ℝ) : ℂ) := by
      rw [Complex.ofReal_cpow hp]; simp [apow]
    set r : ℝ := GlobalTheory.SplitWeil.nabs k x ^ ((d : ℝ) / 2) * N₂ with hr
    have e2 : (ν x : ℂ) * r = 1 := by rw [← sub_eq_zero.1 e, hz, e1, hr]; push_cast; ring
    have e3 : r = 1 := by
      have := congrArg norm e2
      rwa [norm_mul, hν.1, one_mul, norm_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at this
    exact Units.ext (by simpa [e3] using e2))
  refine ⟨((z * N₂ - 1) * N₁)⁻¹ • (z • _ - _), Submodule.smul_mem _ _ (sub_mem (Submodule.smul_mem _ z s2) s3), fun Y hY => ?_, ?_⟩
  · rw [Finset.coe_insert] at hY
    replace hY := fun h => hY ((linearIndepOn_insert (K := k) (f := (Y : Fin n → Fin d → k)) (mt Finset.mem_coe.1 hi)).2 h)
    rw [imp_false, not_and_or, not_not] at hY
    suffices h : ∑ q : bx S ((x⁻¹ : kˣ) * c) ⧸ (bx S c).addSubgroupOf (bx S ((x⁻¹ : kˣ) * c)), Φ₁ (mv S i 1 (q.out : S → k) Y) =
        Φ₁ (mv S i x 0 Y) by simp [h]
    rcases hY with hY | hY
    · have z0 : ∀ y a, Φ (mv S i y a Y) = 0 := fun y a => h0 _ fun h => hY (h.congr fun s hs => mv_row hi y a Y ⟨s, hs⟩)
      simp [hΦ₁, mv_mv hi, z0]
    · obtain ⟨b, hb⟩ := (Submodule.mem_span_range_iff_exists_fun k).1
        ((congrArg (Submodule.span k) (Set.image_eq_range (Y : Fin n → Fin d → k) S)).le hY)
      have eY : Y = mv S i 0 b Y := by
        rw [mv, zero_smul, zero_add, show cmb S b Y = Y i from hb, updateRow_eq_self]
      let f : (S → k) → ℂ := fun a => Φ (mv S i 0 a Y)
      let f₁ : (S → k) → ℂ := fun a => Φ₁ (mv S i 0 a Y)
      have e1 : ∀ a, f₁ a = ∑ q : bx S c ⧸ (bx S c₀).addSubgroupOf (bx S c), f (a + (q.out : bx S c)) := fun a => by
        simp [f₁, f, hΦ₁, mv_mv hi]
      have i0 : ∀ a ∈ bx S c₀, ∀ b, f (b + a) = f b := fun a ha b => by
        simpa [mv_mv hi] using hinv a ha (mv S i 0 b Y)
      have o0 : ∀ a ∉ bx S c, f a = 0 := fun a ha => by_contra fun h => ha (hLc (hLb _ h a (by
        rw [show cmb S a (mv S i 0 a Y) = cmb S a Y from Finset.sum_congr rfl fun s _ => by rw [mv_row hi]]
        simp [mv])))
      have i1 : ∀ a ∈ bx S c, ∀ b, f₁ (b + a) = f₁ b := fun a ha b => by rw [e1, e1, avg_inv _ _ i0 ha]
      have o1 : ∀ a ∉ bx S c, f₁ a = 0 := fun a ha => by rw [e1, avg_off _ _ o0 ha]
      have hm : ∀ a : S → k, a ∈ bx S ((x⁻¹ : kˣ) * c) ↔ (x : k) • a ∈ bx S c := fun a => forall_congr' fun s => by
        have : 0 < valuation k (x : k) := zero_lt_iff.2 (by simp)
        simp [le_inv_mul_iff₀ this]
      rw [eY]
      simp only [mv_mv hi, one_smul, mul_zero, add_zero]
      change ∑ q : bx S ((x⁻¹ : kˣ) * c) ⧸ (bx S c).addSubgroupOf (bx S ((x⁻¹ : kˣ) * c)), f₁ (b + (q.out : bx S _)) = f₁ ((x : k) • b)
      by_cases hbm : b ∈ bx S ((x⁻¹ : kˣ) * c)
      · have := avg_inv (bx S c) _ i1 hbm 0
        rw [zero_add] at this
        rw [this, avg_zero _ _ i1 o1, ← i1 _ ((hm b).1 hbm) 0, zero_add]
      · rw [o1 _ fun h => hbm ((hm b).2 h)]
        refine avg_off _ _ (fun a ha => o1 a fun h => ha ((hm a).2 fun s => ?_)) hbm
        simpa using (mul_le_of_le_one_left' hx1).trans (h s)
  · have := Submodule.smul_mem _ (-((z * N₂ - 1) * N₁)⁻¹)
      (add_mem (sub_mem (Submodule.smul_mem _ z a2) a3) (Submodule.smul_mem _ (z * N₂ - 1) a1))
    convert this using 1
    ext Y
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    field_simp
    ring
end PositivityTheory.KCo
