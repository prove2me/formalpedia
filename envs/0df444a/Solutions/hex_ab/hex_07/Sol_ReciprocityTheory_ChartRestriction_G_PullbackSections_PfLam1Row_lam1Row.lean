-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.PullbackSections.PfLam1Row.lam1Row
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T18:17:02.287741+00:00
-- url     : https://prove2.me/submissions/9d9b2367-4910-4ea9-af15-b0d9aa64c195

import Definitions.hex_bf.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_SupGenTies
import Definitions.hex_d9.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_SumSingleEmbeddingExtendLe
import Definitions.hex_74.hex_5c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_MaxBoundPf
import Definitions.hex_ae.hex_fe.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FlowMajorantFlags
import Definitions.hex_80.hex_bd.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FlagSpanBounds
import Definitions.hex_7d.hex_a5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_BoundedSectionAlgebra
import Definitions.hex_79.hex_71.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_UnipotentSubOneMajorantBound
import Definitions.hex_5e.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_MajPos
import Definitions.hex_78.hex_ce.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_NegLogEpStar
import Theorems.hex_9c.hex_51.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_PfLam1Row_neg_log_epStar
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_aa.hex_20.Thm_Formalism_L2_Pj_mem_cusp
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_d4.hex_dc.Thm_ReciprocityTheory_ChartRestriction_G_FD_BoundedSectionAlgebra_bdd_add
import Theorems.hex_25.hex_cc.Thm_ReciprocityTheory_ChartRestriction_G_FD_BoundedSectionAlgebra_bdd_smul
import Theorems.hex_f5.hex_ef.Thm_ReciprocityTheory_ChartRestriction_G_FD_BoundedSectionAlgebra_bdd_zero
import Theorems.hex_a2.hex_f7.Thm_ReciprocityTheory_ChartRestriction_G_FD_BoundedSectionAlgebra_fj_add
import Theorems.hex_f6.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_BoundedSectionAlgebra_fj_smul
import Theorems.hex_5e.hex_63.Thm_ReciprocityTheory_ChartRestriction_G_FD_BoundedSectionAlgebra_fj_zero
import Theorems.hex_9d.hex_41.Thm_ReciprocityTheory_ChartRestriction_G_FD_Data_Hf_self
import Theorems.hex_38.hex_2a.Thm_ReciprocityTheory_ChartRestriction_G_FD_Data_maj_smul
import Theorems.hex_03.hex_8d.Thm_ReciprocityTheory_ChartRestriction_G_FD_FlagSpanBounds_maj_nonneg
import Theorems.hex_f8.hex_da.Thm_ReciprocityTheory_ChartRestriction_G_FD_FlowMajorantFlags_maj_smul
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
import Theorems.hex_4a.hex_9d.Thm_ReciprocityTheory_ChartRestriction_G_FD_MajorantConjugateTransfer_maj_nonneg
import Theorems.hex_92.hex_20.Thm_ReciprocityTheory_ChartRestriction_G_FD_UnipotentCoefficientShift_maj_smul
import Theorems.hex_d4.hex_9a.Thm_ReciprocityTheory_ChartRestriction_G_FD_maxBound_holds
import Theorems.hex_f8.hex_01.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_PfTies1_dimPos_fr
import Theorems.hex_c6.hex_ed.Thm_ReciprocityTheory_L2DbarEstimates_Ck_normSq
import Theorems.hex_86.hex_2f.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_normSq
import Theorems.hex_fb.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Y_fn_hom_zero
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_1e.hex_12.Thm_Reformulated_AutPerF_Acris_log_pow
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
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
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
attribute [local simp] ReciprocityTheory.L2DbarEstimates.Y.fn_hom_zero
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
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.PullbackSections ReciprocityTheory.ChartRestriction.G.PullbackSections.PfLam1Row
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.Geo.Tor
namespace ReciprocityTheory.ChartRestriction.G.PullbackSections.PfLam1Row
theorem _root_.solution (hMD : ModelDataXSt) : Lam1RowSt := by
  intro D T h hGam large₂ j hj w hrows hL hrn hlast σ hσ f hf k z0 hz0 hhalf hpos
  obtain ⟨e, M, wg, hM, hlM, hwg, hsp, htr, hfw, ⟨B, hlB, hB⟩, hk0⟩ := hMD D T h hGam large₂ j hj w hrows hL hrn σ hσ k

  have hcusp := ((mem_cusp (T.Q.Xo j) T.Q.c (T.U j) (wtA w) w.n f).1 hf).2 σ hσ
  let S : Submodule ℂ (FDSec (T.U j σ).X) :=
    { carrier := {Q | ∀ k, Q k ∈ ((T.U j σ).X k).SS (laU (T.U j σ) (wtA w) w.n k)}
      add_mem' := by
        intro Q R hQ hR k
        refine ⟨BoundedSectionAlgebra.bdd_add _ (hQ k).1 (hR k).1, fun ξ hξ x hx => ?_⟩
        have e1 := BoundedSectionAlgebra.fj_add _ (hQ k).1 (hR k).1 hξ hx 0
        rw [(hQ k).2 ξ hξ x hx, (hR k).2 ξ hξ x hx, add_zero] at e1
        exact e1
      zero_mem' := fun k => ⟨BoundedSectionAlgebra.bdd_zero _ _, fun ξ _ x _ => BoundedSectionAlgebra.fj_zero _ _ _ _ _⟩
      smul_mem' := by
        intro c Q hQ k
        refine ⟨BoundedSectionAlgebra.bdd_smul _ c (hQ k).1, fun ξ hξ x hx => ?_⟩
        have e1 := BoundedSectionAlgebra.fj_smul _ (laU (T.U j σ) (wtA w) w.n k) (Q k) ξ x 0 c
        rw [(hQ k).2 ξ hξ x hx, mul_zero] at e1
        exact e1 }
  have hSS : rdU (T.U j σ) f k ∈ ((T.U j σ).X k).SS (laU (T.U j σ) (wtA w) w.n k) :=
    (Submodule.span_le.2 (fun Q hQ k => hQ k) : holSub _ _ ≤ S) hcusp k
  have hmax := maxBound_holds D.R.r e.toX (laU (T.U j σ) (wtA w) w.n k) (rdU (T.U j σ) f k) M wg hSS hM hsp
    hwg htr z0 hz0 hhalf hpos

  have hfw0 : 0 < (fdeg D.host.E : ℝ) * wg + 2 := by positivity
  set ep := epStar M (fdeg D.host.E) wg e.k0 with hepdef
  have hep : 0 < ep := by
    rw [hepdef]; unfold epStar
    exact lt_min one_pos (div_pos Real.pi_pos
      (mul_pos (mul_pos (mul_pos hM hfw0) e.minWeight_pos) (Real.log_pos (by norm_num))))
  have hmax' : ∀ v ∈ e.L', v ≠ 0 → ∃ τ : ((T.U j σ).X k).Ψ,
      ep ≤ ((T.U j σ).X k).maj z0 τ (Data.emb τ.1 v) := hmax
  have hc : ∀ τ : ((T.U j σ).X k).Ψ, ((T.U j σ).X k).c τ = e.k0 := fun τ => by
    unfold Data.c; rw [e.ξ0_abs τ]; ring

  have hr : 0 < D.R.r := (PfTies1.dimPos_fr D).2
  have hne : ∃ v ∈ ((T.U j σ).X k).Λ, v ≠ 0 := by
    have hL' : ∃ y ∈ e.L', y ≠ 0 := by
      by_contra hcon
      push_neg at hcon
      have hx0 : (Pi.single (⟨0, hr⟩ : Fin D.R.r) (1 : D.host.E)) ∈ e.L' := by
        refine e.L'_dual _ (fun y hy => ?_)
        rw [hcon y hy]
        simp [herm]
        exact isIntegral_zero
      exact Pi.single_ne_zero_iff.2 one_ne_zero (hcon _ hx0)
    obtain ⟨y, hy, hy0⟩ := hL'
    exact ⟨_, e.NC_sub y hy, smul_ne_zero (Nat.cast_ne_zero.2 e.NC_pos.ne') hy0⟩
  obtain ⟨v0, hv0, hv00⟩ := hne
  have hBpos : 0 < B := by
    obtain ⟨a, ha0, -, hab⟩ := hB v0 hv0 hv00
    obtain ⟨τ⟩ : Nonempty (D.host.E →+* ℂ) := inferInstance
    exact lt_of_lt_of_le (norm_pos_iff.2 ((map_ne_zero τ).2 ha0)) (hab τ)
  set m := e.k0 * ep / B ^ 2 with hmdef
  have hm : 0 < m := div_pos (mul_pos e.minWeight_pos hep) (pow_pos hBpos 2)
  have hlow : ∀ v ∈ ((T.U j σ).X k).Λ, v ≠ 0 → m ≤ ∑ τ, ((T.U j σ).X k).c τ * ((T.U j σ).X k).maj z0 τ (Data.emb τ.1 v) := by
    intro v hv hv0
    obtain ⟨a, ha0, hav, hab⟩ := hB v hv hv0
    obtain ⟨τ0, hτ0'⟩ := hmax' _ hav (smul_ne_zero ha0 hv0)
    have hemb : Data.emb τ0.1 (a • v) = (τ0.1 a) • Data.emb τ0.1 v := by
      funext i; simp [Data.emb]
    rw [hemb, Data.maj_smul ((T.U j σ).X k) (Data.Hf_self ((T.U j σ).X k) hz0 τ0)] at hτ0'
    have hmaj0 := FlagSpanBounds.maj_nonneg ((T.U j σ).X k) hz0 τ0 (Data.emb τ0.1 v)
    have hns : Complex.normSq (τ0.1 a) ≤ B ^ 2 := by
      rw [Complex.normSq_eq_norm_sq]
      exact pow_le_pow_left₀ (norm_nonneg _) (hab τ0.1) 2
    have hterm : ∀ τ, 0 ≤ ((T.U j σ).X k).c τ * ((T.U j σ).X k).maj z0 τ (Data.emb τ.1 v) := fun τ =>
      mul_nonneg (by rw [hc]; exact e.minWeight_pos.le) (FlagSpanBounds.maj_nonneg ((T.U j σ).X k) hz0 τ _)
    have h1 : ep / B ^ 2 ≤ ((T.U j σ).X k).maj z0 τ0 (Data.emb τ0.1 v) := by
      rw [div_le_iff₀ (pow_pos hBpos 2)]; nlinarith
    calc m = e.k0 * (ep / B ^ 2) := by rw [hmdef]; ring
      _ ≤ e.k0 * ((T.U j σ).X k).maj z0 τ0 (Data.emb τ0.1 v) := mul_le_mul_of_nonneg_left h1 e.minWeight_pos.le
      _ = ((T.U j σ).X k).c τ0 * ((T.U j σ).X k).maj z0 τ0 (Data.emb τ0.1 v) := by rw [hc]
      _ ≤ ∑ τ, ((T.U j σ).X k).c τ * ((T.U j σ).X k).maj z0 τ (Data.emb τ.1 v) :=
        Finset.single_le_sum (fun τ _ => hterm τ) (Finset.mem_univ τ0)
  have hle : m ≤ ((T.U j σ).X k).firstMinimumSq z0 :=
    le_csInf ⟨_, v0, hv0, hv00, rfl⟩ (fun t ⟨v, hv, hv0', ht⟩ => ht ▸ hlow v hv hv0')
  refine ⟨lt_of_lt_of_le hm hle, ?_⟩
  have h1 : Real.log (1 / ((T.U j σ).X k).firstMinimumSq z0) ≤ Real.log (1 / m) :=
    Real.log_le_log (one_div_pos.2 (lt_of_lt_of_le hm hle)) (one_div_le_one_div_of_le hm hle)
  have h2 : Real.log (1 / m) = -Real.log e.k0 - Real.log ep + 2 * Real.log B := by
    rw [hmdef, one_div, Real.log_inv, Real.log_div (mul_pos e.minWeight_pos hep).ne' (pow_pos hBpos 2).ne',
      Real.log_mul e.minWeight_pos.ne' hep.ne', Real.log_pow]
    push_cast; ring
  have h3 := neg_log_epStar M (fdeg D.host.E) wg e.k0 hM hfw0 e.minWeight_pos e.k0_le
  have h4 : -Real.log e.k0 ≤ 3 * large₂.sc.L := by rw [one_div, Real.log_inv] at hk0; linarith
  have h5 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
  have h6 : max 0 (Real.log M + Real.log ((fdeg D.host.E : ℝ) * wg + 2) + Real.log 2) ≤ 32 * large₂.sc.L + 1 :=
    max_le (by linarith) (by linarith)
  rw [← hepdef] at h3
  linarith
end ReciprocityTheory.ChartRestriction.G.PullbackSections.PfLam1Row
