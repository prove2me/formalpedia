-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.EtaleWeightGaps.Inh.combHyps_inhabited
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T12:42:02.781242+00:00
-- url     : https://prove2.me/submissions/76c7afdb-cbe8-4d15-b500-4adf1cdbec66

import Definitions.hex_a6.hex_03.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_WeightedPrimeSumBound
import Definitions.hex_78.hex_6c.Def_Formalism_SharpRestriction_InertJacobiLevels_HostFam
import Definitions.hex_65.hex_54.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_WeightAlgebra
import Definitions.hex_a3.hex_ba.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_SubsingletonRankIndicatorIff
import Definitions.hex_ab.hex_0b.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_SubsingletonQuotientOfIdealEqTop
import Theorems.hex_3c.hex_43.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Inh_jid_top_one
import Theorems.hex_68.hex_0e.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Inh_pts_empty
import Theorems.hex_b9.hex_64.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Inh_inBasis_of
import Theorems.hex_49.hex_7c.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Inh_inCurve_of
import Theorems.hex_7e.hex_4a.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Inh_inTie_of
import Theorems.hex_e9.hex_17.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Inh_inLift_of
import Theorems.hex_28.hex_8b.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Inh_heights_of
import Theorems.hex_de.hex_f1.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Inh_provS_sub
import Theorems.hex_03.hex_72.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Inh_oneS_mem
import Theorems.hex_ab.hex_f2.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Inh_mlat_eq_span
import Theorems.hex_57.hex_da.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Inh_supN_oneS
import Theorems.hex_78.hex_4a.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Inh_sWS_ne
import Theorems.hex_68.hex_f4.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Inh_log_sWS
import Theorems.hex_b0.hex_08.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Inh_nonZeroComp_oneS
import Theorems.hex_03.hex_26.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Inh_subMulS
import Theorems.hex_f5.hex_ed.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Inh_wwc_sWS
import Theorems.hex_e8.hex_3c.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Inh_depth_le_zeroS
import Theorems.hex_f1.hex_32.Thm_P2M_Formalism_MainNotions_Gaps_EtaleWeightGaps_Inh_lam_nonneg__5de039663a65
import Theorems.hex_e6.hex_fa.Thm_P2M_Formalism_MainNotions_Gaps_EtaleWeightGaps_Inh_sW_sizes__9f314b42d667
import Theorems.hex_ea.hex_f3.Thm_P2M_Formalism_MainNotions_Gaps_EtaleWeightGaps_Inh_pN_nonneg__d2053bbc4fb2
import Theorems.hex_ab.hex_9e.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Inh_rescaled_dimension_product_nonneg
import Theorems.hex_de.hex_c4.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Inh_growth_constant_nonneg
import Theorems.hex_49.hex_b2.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Inh_sgOf_add
import Theorems.hex_85.hex_f1.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Inh_sg_wL
import Theorems.hex_c5.hex_65.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Inh_not_sg_wF
import Theorems.hex_cd.hex_a8.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Inh_not_signCondition_baseFormWeight
import Theorems.hex_ca.hex_cb.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Inh_not_sg_ka
import Theorems.hex_33.hex_32.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Inh_signCondition_of_secondWeight
import Theorems.hex_47.hex_c5.Thm_P2M_Formalism_MainNotions_Gaps_EtaleWeightGaps_Inh_dimY_pos__8ad1f21befef
import Theorems.hex_18.hex_5e.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Inh_sep_of_setCn
import Theorems.hex_ff.hex_d2.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Inh_subm_top
import Theorems.hex_a8.hex_5d.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Inh_subm_le
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_88.hex_c7.Thm_Formalism_MainNotions_WeightFamilies_Wt_one_le_size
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
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Module
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps Formalism.MainNotions.Gaps.EtaleWeightGaps.Inh
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D}
open Formalism.MainNotions.DIV.Inh
namespace Formalism.MainNotions.Gaps.EtaleWeightGaps.Inh
theorem _root_.solution (K : Type) [Field K] [NumberField K] (e : 𝓞 K ≃+* D.what₂.O) (P : ModuliIntegralCharts.Prov D)
    (hP : ∀ j, 1 ≤ j → j ≤ D.R.m → HasDat P j)
    (hPt : ∀ (d : P.Dat) (p : ℕ), Nonempty ((P.loc d p).Pt (P.loc d p).YY))
    (τ0 : D.what₂.Tau) (large₂ : SizeData₂ D) (Kc : KAdm) (H : KHyp) (Ch Ah Cq Aq C2 A2 CR CT G0 PH Prw Pet Pd h0 : ℝ)
    (ka wL wF : WeightFamilies.Wt D D.R.m) (T nP nW : ℕ)
    (hN : NumRun large₂ (provS D K e (SgOf τ0 (wL.aP τ0 (lastP D D.R.m)) wL.n)) Kc H Ch Ah Cq Aq C2 A2 CR CT G0 PH Prw Pet Pd
      ka wL wF T nP nW h0 τ0) :
    ∃ (X : Prov D (provS D K e (SgOf τ0 (wL.aP τ0 (lastP D D.R.m)) wL.n)) P)
      (S : Scal (provS D K e (SgOf τ0 (wL.aP τ0 (lastP D D.R.m)) wL.n)))
      (G : GlobalFamilyData (X D.R.m (h1m D) le_rfl) ka wL wF) (Qf : ∀ la, LocalPointData G la),
      CombHyps large₂ X Kc H Ch Ah Cq Aq C2 A2 CR CT D.R.m (h1m D) le_rfl S ka wL wF T nP nW h0 0 G G0 PH Prw Pet Pd Qf := by
  classical
  set Sg := SgOf τ0 (wL.aP τ0 (lastP D D.R.m)) wL.n with hSg
  have hadd : ∀ j w w', Sg j w → Sg j w' → Sg j (wadd w w') := sgOf_add τ0 _ _
  set B := provS D K e Sg with hB
  let X : Prov D B P := fun j h1 h2 =>
    pjS e Sg hadd P j (hP j h1 h2).choose (hP j h1 h2).choose_spec.1 (hP j h1 h2).choose_spec.2
      (hPt (hP j h1 h2).choose)
  have hd1 := (hP D.R.m (h1m D) le_rfl).choose_spec.1
  have hd2 := (hP D.R.m (h1m D) le_rfl).choose_spec.2
  have hpt := hPt (hP D.R.m (h1m D) le_rfl).choose
  set Xm := X D.R.m (h1m D) le_rfl with hXm
  have hXd : Xm = pjS e Sg hadd P D.R.m (hP D.R.m (h1m D) le_rfl).choose hd1 hd2 hpt := rfl
  have hm : ¬ D.R.m < D.R.m := lt_irrefl _
  obtain ⟨c1, -, -, -, -, -, -, -, -, -, -, -, -, c14, c15, c16, -⟩ := hN.setC
  have hL : Sg D.R.m wL := sg_wL τ0
  have hs := sep_of_setCn τ0 hN.setC
  haveI hka : Subsingleton (B.Cusp D.R.m ka) :=
    provS_sub e (not_sg_ka τ0 (c1.trans c14) c15.1 c16.1 (c16.2.1 τ0 (lastP D D.R.m)) hs)
  haveI hwF : Subsingleton (B.Cusp D.R.m wF) := provS_sub e (not_sg_wF τ0 hs)
  haveI hwF0 : Subsingleton (B.Cusp D.R.m (Xm.wF0 wL wF)) := provS_sub e (not_signCondition_baseFormWeight τ0 Xm hs)
  have hww : Xm.WWc (sWS K wL) wL = B.Mlat D.R.m wL := wwc_sWS e hadd P _ hd1 hd2 hpt wL
  let G : GlobalFamilyData Xm ka wL wF :=
    { N := 1, w := fun _ => oneS e hL, del := 0, th' := Fin.elim0, rz := 0, alz := Fin.elim0, th0 := Fin.elim0,
      zc := Fin.elim0, rq := 0, th := Fin.elim0, iet := 1, et := 0, mx := fun _ => 0 }
  have hJ : ∀ la, Jid Xm la G.w = ⊤ := fun la => jid_top_one Xm la G.w (dimY_pos' D (h1m D))
  let Qf : ∀ la, LocalPointData G la := fun la =>
    { y := fun ζ => ((pts_empty G (hJ la)).false ζ).elim, g0 := 0, c := fun _ => 0 }
  have hsz : ∀ w : WeightFamilies.Wt D D.R.m, 0 ≤ w.size := fun w => by linarith [WeightFamilies.Wt.one_le_size w]
  have hPoly := hN.poly
  obtain ⟨-, -, hG0, hPrw, -⟩ := hPoly
  refine ⟨X, ⟨sWS K wL, 1, 1, 1⟩, G, Qf, ?_⟩
  unfold CombHyps
  refine ⟨?_, ?_, ?_, ?_, fun h => absurd h hm, ?_, fun i => i.elim0, ?_, ?_, fun h => absurd h hm, ?_, ?_, ?_, hN.page,
    by simp [ShareRd], ?_, ?_, hN.poly, fun la => inBasis_of G (hJ la) rfl, fun la => inCurve_of _ (hJ la),
    fun la => inTie_of _ (hJ la) _, fun la _ _ _ => inLift_of _ (hJ la) _, ?_, ?_, ?_, heights_of G Qf hJ rfl _ _ _ _⟩
  ·
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hN.h4
    obtain ⟨w2, hw2⟩ := hN.g2
    have hW2 : Sg D.R.m w2 := signCondition_of_secondWeight τ0 hw2 hs
    refine ⟨hN.parA, hN.setC, ?_, ?_, ?_, hN.h3, ?_, hN.Tx⟩
    · obtain ⟨s1, s2, s3⟩ := sW_sizes' wL
      refine ⟨sWS_ne wL, one_ne_zero, one_ne_zero, one_ne_zero,
        fun σ => ⟨(log_sWS wL σ).symm ▸ s1, (log_sWS wL σ).symm ▸ s2⟩, D.host.pde, Set.mem_insert _ _, fun σ => ?_,
        1009 * Zb D large₂, le_rfl, ?_⟩
      · have e1 : Real.log ‖σ (((1 : 𝓞 K) : K))‖ = 0 := by simp
        refine ⟨(log_sWS wL σ).symm ▸ s3, ?_, ?_, ?_⟩ <;> (try rw [e1]) <;> [exact mul_nonneg (lam_nonneg' D) (hsz _);
          exact mul_nonneg (mul_nonneg zero_le_two (lam_nonneg' D)) (hsz _); exact mul_nonneg (mul_nonneg zero_le_two (lam_nonneg' D)) (hsz _)]
      · refine ⟨⟨{oneS e hL}, ?_, fun _ => 0, ?_, ?_⟩, ⟨∅, by simp, subm_top _, by simp⟩, ⟨∅, by simp, subm_top _, by simp⟩,
          ⟨∅, by simp, subm_top _, by simp⟩⟩
        · rw [Finset.coe_singleton, hww, mlat_eq_span e hL]
        · intro σ g hg
          rw [Finset.mem_singleton] at hg
          rw [hg, supN_oneS, Real.log_one]
        · simp only [Finset.sum_const_zero, zero_div]
          exact mul_nonneg (growth_constant_nonneg large₂ B) (hsz _)
    · refine ⟨fun _ => le_rfl, by simp, ?_⟩
      simpa using (pN_nonneg' large₂ wL)
    · exact ⟨le_of_eq hww, subm_le _ _, subm_le _ _, subm_le _ _⟩
    · refine ⟨a1, a2, a3, a4, a5, a6, 1009 * Zb D large₂, 81 * Zb D large₂ ^ 2, le_rfl, le_rfl, fun h => absurd h hm, w2, hw2,
        oneS e hW2, oneS_mem e hW2, nonZeroComp_oneS e hadd P _ hd1 hd2 hpt hW2, fun σ => ?_⟩
      rw [supN_oneS e _, Real.log_one]
      exact (rescaled_dimension_product_nonneg large₂ wL)
  ·
    exact ⟨by rw [show B.Mlat D.R.m ka = ⊥ from Subsingleton.elim _ _]; exact Submodule.fg_bot, subm_top _⟩
  ·
    intro F σ
    rw [Subsingleton.elim F 0, (B.supN_eq_zero _ _ _ _).2 rfl, (B.l2Norm_eq_zero_iff _ _ _ _).2 rfl]
    simp
  ·
    intro F _ hF
    exact absurd (Subsingleton.elim F 0) hF
  ·
    refine ⟨?_, fun _ => oneS_mem e hL, ?_, fun σ k => by rw [supN_oneS e _, Real.log_one], ?_⟩
    · rw [Set.range_const, hww, mlat_eq_span e hL]
    · show Real.log ((1 : ℕ) : ℝ) ≤ _
      simp only [Nat.cast_one, Real.log_one]
      exact mul_nonneg hPrw (by linarith [WeightFamilies.Wt.one_le_size wL])
    · show (∑ _σ : K →+* ℂ, (0 : ℝ)) / _ ≤ _
      simp only [Finset.sum_const_zero, zero_div]
      exact mul_nonneg hG0 (hsz _)
  ·
    refine ⟨fun k => k.elim0, fun k => k.elim0, Fin.elim0, ?_⟩
    simp [Formalism.MainNotions.Gaps.SizeBoundsAlt.detPoly]
  ·
    refine ⟨?_, fun i => i.elim0, subm_top _, fun i => i.elim0⟩
    unfold WeightFamilies.rhoP
    haveI : Subsingleton (B.Mlat D.R.m ka) := inferInstance
    exact (Module.finrank_zero_of_subsingleton).symm
  ·
    refine ⟨0, ⟨fun _ => 0, fun σ f => ?_⟩, ?_⟩
    · rw [Subsingleton.elim f 0, (B.l2Norm_eq_zero_iff _ _ _ _).2 rfl]; simp
    · intro σ f g; simp
  ·
    exact subMulS e hadd P _ hd1 hd2 hpt
  ·
    show Real.log (finrank B.KO (B.Cusp D.R.m ka) : ℝ) ≤ Pd
    rw [Module.finrank_zero_of_subsingleton]; simpa using hN.pd
  · unfold ShareRho; simp only [CharP.cast_eq_zero]; positivity
  · unfold ShareRhoP; simp only [CharP.cast_eq_zero]; positivity
  ·
    intro la
    refine Submodule.span_le.2 ?_
    rintro v ⟨al, θ, -, -, rfl⟩
    rw [Subsingleton.elim θ 0, map_zero, map_zero, mul_zero]
    exact Submodule.zero_mem _
  ·
    intro la
    refine Submodule.span_le.2 ?_
    rintro v ⟨F, -, rfl⟩
    simp only [Subsingleton.elim F 0, map_zero]
    exact Submodule.zero_mem _
  ·
    intro la y
    refine ⟨fun h => absurd h hm, fun _ => ?_⟩
    have h1 : Xm.depth (sWS K wL) wL la y ≤ 0 := depth_le_zeroS e hadd P _ hd1 hd2 hpt hL la y
    show Xm.depth (sWS K wL) wL la y ≤ (((0 : HeightOneSpectrum (𝓞 B.KO) → ℝ) la : ℝ) : EReal)
    simpa using h1
end Formalism.MainNotions.Gaps.EtaleWeightGaps.Inh
