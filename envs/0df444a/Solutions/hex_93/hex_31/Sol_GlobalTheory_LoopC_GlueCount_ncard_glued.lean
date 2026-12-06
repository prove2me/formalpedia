-- Prove2me | solution 1 for GlobalTheory.LoopC.GlueCount.ncard_glued
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-05T18:48:15.344072+00:00
-- url     : https://prove2.me/submissions/9c42e192-5b11-47dc-9273-98d1fe7b36f5

import Mathlib
import Definitions.hex_70.hex_37.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowMinor
import Definitions.hex_93.hex_91.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CongruenceAtSplitFrobeniusHolds
import Definitions.hex_6c.hex_a9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AbsoluteAmplitudeSecondOfSource
import Definitions.hex_31.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CyclicDiscriminantLatticesFormOneGenus
import Definitions.hex_43.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemOfPerpPerp
import Definitions.hex_4e.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsForallHomEq
import Definitions.hex_58.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUniquePlace
import Definitions.hex_4c.hex_46.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NcardGluedMiddleLatticesEqPowPrimeSubOne
import Theorems.hex_f2.hex_fe.Thm_GlobalTheory_LoopC_GlueCount_smul_mem_int
import Theorems.hex_0c.hex_e7.Thm_GlobalTheory_LoopC_GlueCount_int_mul
import Theorems.hex_c0.hex_89.Thm_GlobalTheory_LoopC_GlueCount_star_int_mul
import Theorems.hex_a7.hex_74.Thm_GlobalTheory_LoopC_GlueCount_exists_eq_glue
import Theorems.hex_1b.hex_53.Thm_GlobalTheory_LoopC_GlueCount_glue_eq_of_sub_mem
import Theorems.hex_dd.hex_ef.Thm_GlobalTheory_LoopC_GlueCount_sub_mem_of_glue_eq
import Theorems.hex_f4.hex_8d.Thm_GlobalTheory_LoopC_GlueCount_glue_mem
import Theorems.hex_43.hex_5d.Thm_Formalism_FrobeniusOrbits_Inertia_algebraMap_smul
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_43.hex_88.Thm_Formalism_HermitianLatticesTheory_dualBasic_mem_dual
import Theorems.hex_6d.hex_1a.Thm_Formalism_HermitianLatticesTheory_dualLattice
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_ef.hex_d3.Thm_GlobalTheory_AbLaw_ExtProd_secMulHom_tmul
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_a3.hex_71.Thm_GlobalTheory_FiniteFlatKilled_postcomp_apply
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_ba.hex_83.Thm_GlobalTheory_HopfQuot_ev_tmul
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_0d.hex_d2.Thm_GlobalTheory_IndefiniteRowSideFullHecke_BalancedHermitianSpace_IsBalancedSpace_eq
import Theorems.hex_e2.hex_40.Thm_GlobalTheory_Inertia_negIndex_neg
import Theorems.hex_6a.hex_2f.Thm_GlobalTheory_Inertia_posIndex_neg
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_9a.hex_55.Thm_GlobalTheory_KuennethOne_glue
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_4e.hex_ca.Thm_GlobalTheory_Mass_RowPerp_swap_mem
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_29.hex_73.Thm_GlobalTheory_UU_mem_kSubgroup
import Theorems.hex_20.hex_33.Thm_GlobalTheory_UnivPol_pol_A
import Theorems.hex_8a.hex_2f.Thm_GlobalTheory_UnivPol_pol_L
import Theorems.hex_bc.hex_08.Thm_GlobalTheory_UnivPol_pol_g
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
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
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_4a.hex_f3.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_glue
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
attribute [local simp] GlobalTheory.AbLaw.CechOne.kerEquiv_val
attribute [local simp] GlobalTheory.AbLaw.ExtProd.secMulHom_tmul
attribute [local simp] GlobalTheory.AbLaw.SecOnR.baseChangeEquiv_tmul
attribute [local simp] GlobalTheory.AbLaw.cechLBBaseChangeIso_hom
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.FiniteFlatKilled.postcomp_apply
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.HopfQuot.ev_tmul
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.Inertia.negIndex_neg
attribute [local simp] GlobalTheory.Inertia.posIndex_neg
attribute [local simp] GlobalTheory.KuennethOne.appLE_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_appLE
attribute [local simp] GlobalTheory.KuennethOne.rs_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_self
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.LocalLattice.hermPairing_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.UU.mem_kSubgroup
attribute [local simp] GlobalTheory.UnivPol.pol_A
attribute [local simp] GlobalTheory.UnivPol.pol_L
attribute [local simp] GlobalTheory.UnivPol.pol_g
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.restrictPoints_val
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
open NumberField Module Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt GlobalTheory.LoopC
open scoped ENNReal Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LoopC GlobalTheory.LoopC.GlueCount
open Formalism.HermitianLatticesTheory GlobalTheory.Mass.RowPerp
variable {K V W : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
  [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] [AddCommGroup W] [Module K W] [Module (𝓞 K) W]
  [IsScalarTower (𝓞 K) K W]
variable {h : V →ₗ⋆[K] V →ₗ[K] K} {h0 : W →ₗ⋆[K] W →ₗ[K] K} {ι : W →ₗ[K] V} {z : V} {T : ℕ}
  {B : Submodule K V} {L : Submodule (𝓞 K) W}
namespace GlobalTheory.LoopC.GlueCount
theorem _root_.solution [FiniteDimensional K W] (hs : h.IsSymm) (hι : ∀ x y, h (ι x) (ι y) = h0 x y)
    (hn0 : h0.Nondegenerate) (hT : T ≠ 0)
    (hz : h z z = -(T : K)) (hzι : ∀ w, h z (ι w) = 0) (hB : ∀ v, v ∈ B ↔ ∃ w, ∃ c : K, v = ι w + c • z)
    (hL : Submodule.IsLattice K L) (hI : IsIntegralLat h0 L)
    (hc : GlobalTheory.Mass.CyclicGenus.Cyc (dual h0 L) L (Ideal.span {(T : 𝓞 K)})) (n : ℕ)
    (hcount : ∀ c : 𝓞 K, star (c : K) = (c : K) → IsCoprime c (T : 𝓞 K) →
      Nat.card {a : 𝓞 K ⧸ Ideal.span {(T : 𝓞 K)} // ∃ x y : 𝓞 K, Ideal.Quotient.mk _ x = a ∧
        (y : K) = star (x : K) ∧ x * y - c ∈ Ideal.span {(T : 𝓞 K)}} = n) :
    (glued h ι z B L).Finite ∧ (glued h ι z B L).ncard = n := by
  have inj := IsFractionRing.injective (𝓞 K) K
  have hT' : (T : K) ≠ 0 := Nat.cast_ne_zero.2 hT
  have hs0 : h0.IsSymm := ⟨fun a b => by rw [← hι, ← hι]; exact hs.eq _ _⟩
  have hinj : Function.Injective ι := (injective_iff_map_eq_zero ι).2 fun w hw =>
    hn0.1 w fun y => by rw [← hι, hw, map_zero, LinearMap.zero_apply]
  obtain ⟨x0, hx0, hgen, hann⟩ := hc
  replace hgen : ∀ y ∈ dual h0 L, ∃ a : 𝓞 K, y - (a : K) • x0 ∈ L := fun y hy => by
    obtain ⟨a, ha⟩ := hgen y hy
    exact ⟨a, by rwa [← algebraMap_smul K a] at ha⟩
  replace hann : ∀ r : 𝓞 K, (r : K) • x0 ∈ L ↔ r ∈ Ideal.span {(T : 𝓞 K)} := fun r => by
    rw [← hann, ← algebraMap_smul K r]
  have hx1 := (dualBasic_mem_dual h0 L x0).1 hx0
  have hx2 : ∀ l ∈ L, h0 x0 l ∈ (1 : Submodule (𝓞 K) K) := fun l hl => swap_mem hs0 (hx1 l hl)
  have hTx : (T : K) • x0 ∈ L := by simpa using (hann T).2 (Ideal.mem_span_singleton_self _)
  obtain ⟨c, hc⟩ := Submodule.mem_one.1 (hx2 _ hTx)
  rw [map_smul, smul_eq_mul] at hc
  have hcs : star (c : K) = c := by
    change star (algebraMap (𝓞 K) K c) = algebraMap (𝓞 K) K c
    rw [hc, star_mul', star_natCast]
    exact congrArg _ (hs0.eq x0 x0)
  have hx3 : h0 x0 x0 = (c : K) * (T : K)⁻¹ := by
    change _ = algebraMap (𝓞 K) K c * _
    rw [hc]; field_simp
  have hdiv : ∀ a : 𝓞 K, (a : K) * (T : K)⁻¹ ∈ (1 : Submodule (𝓞 K) K) ↔ a ∈ Ideal.span {(T : 𝓞 K)} := fun a => by
    rw [Submodule.mem_one, Ideal.mem_span_singleton']
    refine exists_congr fun o => ?_
    rw [eq_mul_inv_iff_mul_eq₀ hT', ← inj.eq_iff, map_mul, map_natCast]
  have hstarT : ∀ a a' : 𝓞 K, (a' : K) = star (a : K) → a ∈ Ideal.span {(T : 𝓞 K)} →
      a' ∈ Ideal.span {(T : 𝓞 K)} := fun a a' e ha => by
    rw [← hdiv] at ha ⊢
    obtain ⟨o, ho⟩ := Submodule.mem_one.1 ha
    have := star_int_mul o (Submodule.mem_one.2 ⟨1, rfl⟩)
    change star (algebraMap (𝓞 K) K o) * _ ∈ _ at this
    rwa [ho, map_one, mul_one, star_mul', star_inv₀, star_natCast, ← e] at this
  have : Finite (𝓞 K ⧸ Ideal.span {(T : 𝓞 K)}) := Ideal.finiteQuotientOfFreeOfNeBot _ (by
    rw [Ne, Ideal.span_singleton_eq_bot]; exact Nat.cast_ne_zero.2 hT)
  have hunit : IsUnit (Ideal.Quotient.mk (Ideal.span {(T : 𝓞 K)}) c) := by
    rw [isUnit_iff_mem_nonZeroDivisors_of_finite, mem_nonZeroDivisors_iff_right]
    intro q hq
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
    rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem, ← hdiv] at hq
    rw [Ideal.Quotient.eq_zero_iff_mem]
    obtain ⟨a', ha'⟩ := star_algebraMap_ringOfIntegers_mem_range a
    change (a' : K) = star (a : K) at ha'
    refine hstarT a' a (by rw [ha', star_star]) ((hann _).1 ?_)
    rw [← (dualLattice (𝓞 K) K W h0 hs0 hn0 star_algebraMap_ringOfIntegers_mem_range L hL).2.1, dualBasic_mem_dual]
    intro w hw
    obtain ⟨b, hb⟩ := hgen w hw
    refine swap_mem hs0 ?_
    convert Submodule.add_mem _ (int_mul b hq) (int_mul a (hx2 _ hb)) using 1
    simp only [map_sub, LinearMap.map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul, starRingEnd_apply,
      RingHom.id_apply, hx3, ha', star_star, map_mul]
    ring
  obtain ⟨q, hq⟩ := hunit.exists_right_inv
  obtain ⟨d, rfl⟩ := Ideal.Quotient.mk_surjective q
  rw [← map_mul, ← map_one (Ideal.Quotient.mk _), Ideal.Quotient.eq] at hq
  obtain ⟨d', hd'⟩ := star_algebraMap_ringOfIntegers_mem_range d
  change (d' : K) = star (d : K) at hd'
  have hq' : c * d' - 1 ∈ Ideal.span {(T : 𝓞 K)} := hstarT _ _ (by
    simp only [map_sub, map_mul, map_one, star_sub, star_mul', star_one, hcs, hd']) hq
  obtain ⟨k, hk⟩ : ∃ k, k * (T : 𝓞 K) = c * (c * d * d') - 1 := by
    obtain ⟨e, he⟩ := Ideal.mem_span_singleton'.1 hq
    obtain ⟨e', he'⟩ := Ideal.mem_span_singleton'.1 hq'
    exact ⟨e * (c * d') + e', by linear_combination (c * d') * he + he'⟩
  have hcnt := hcount (c * d * d') (by
    simp only [map_mul, star_mul', hcs, hd', star_star]; ring) ⟨c, -k, by linear_combination -hk⟩
  generalize c * d * d' = c' at hk hcnt
  have hnorm : ∀ a a' : 𝓞 K, (a' : K) = star (a : K) →
      (h0 ((a : K) • x0) ((a : K) • x0) - (T : K)⁻¹ ∈ (1 : Submodule (𝓞 K) K) ↔
        a * a' - c' ∈ Ideal.span {(T : 𝓞 K)}) := fun a a' e => by
    have : h0 ((a : K) • x0) ((a : K) • x0) - (T : K)⁻¹ = ((a * a' * c - 1 : 𝓞 K) : K) * (T : K)⁻¹ := by
      simp only [map_sub, LinearMap.map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul, starRingEnd_apply,
        RingHom.id_apply, hx3, e, map_mul, map_one]
      ring
    rw [this, hdiv, Ideal.mem_span_singleton', Ideal.mem_span_singleton']
    constructor
    · rintro ⟨o, ho⟩
      exact ⟨o * c' - a * a' * k, by linear_combination c' * ho - a * a' * hk⟩
    · rintro ⟨o, ho⟩
      exact ⟨o * c + k, by linear_combination c * ho + hk⟩
  choose r hr using Ideal.Quotient.mk_surjective (I := Ideal.span {(T : 𝓞 K)})
  have hg : ∀ a : 𝓞 K, glue ι z T L ((r (Ideal.Quotient.mk _ a) : K) • x0) = glue ι z T L ((a : K) • x0) :=
    fun a => glue_eq_of_sub_mem (by
      have := (hann _).2 (Ideal.Quotient.eq.1 (hr (Ideal.Quotient.mk _ a)))
      simpa only [map_sub, sub_smul] using this)
  have hbij : Set.BijOn (fun q => glue ι z T L ((r q : K) • x0))
      {a : 𝓞 K ⧸ Ideal.span {(T : 𝓞 K)} | ∃ x y : 𝓞 K, Ideal.Quotient.mk _ x = a ∧
        (y : K) = star (x : K) ∧ x * y - c' ∈ Ideal.span {(T : 𝓞 K)}} (glued h ι z B L) := by
    refine ⟨?_, fun q _ q' _ e => ?_, fun M hM => ?_⟩
    · rintro _ ⟨a, a', rfl, e, ha⟩
      change glue ι z T L _ ∈ _
      rw [hg]
      refine glue_mem hs hι hinj hT hz hzι hB hL hI (smul_mem_int a hx0) ?_ ((hnorm a a' e).2 ha) fun w hw => ?_
      · rw [smul_comm]; exact smul_mem_int a hTx
      · obtain ⟨b, hb⟩ := hgen w hw
        obtain ⟨o, ho⟩ := Ideal.mem_span_singleton'.1 ha
        have h1 := (hann (b * a' * c * a - b)).2 (Ideal.mem_span_singleton'.2
          ⟨b * (o * c + k), by linear_combination b * c * ho + b * hk⟩)
        refine ⟨b * a' * c, ?_⟩
        convert L.sub_mem hb h1 using 1
        simp only [map_sub, map_mul]
        module
    · have := sub_mem_of_glue_eq hinj hT hz hzι e
      have h1 := (hann (r q - r q')).1 (by simpa only [map_sub, sub_smul] using this)
      rwa [← Ideal.Quotient.eq, hr, hr] at h1
    · obtain ⟨y, hy, hn, rfl⟩ := exists_eq_glue hs hι hT hz hzι hB hM
      obtain ⟨a, ha⟩ := hgen y hy
      obtain ⟨a', ha'⟩ := star_algebraMap_ringOfIntegers_mem_range a
      have hy1 := (dualBasic_mem_dual h0 L y).1 hy
      refine ⟨Ideal.Quotient.mk _ a, ⟨a, a', rfl, ha', (hnorm a a' ha').1 ?_⟩,
        (hg a).trans (glue_eq_of_sub_mem ha).symm⟩
      convert Submodule.add_mem _ (Submodule.sub_mem _ (Submodule.sub_mem _ hn (hy1 _ ha))
        (swap_mem hs0 (hy1 _ ha))) (hI _ ha _ ha) using 1
      generalize (a : K) • x0 = y'
      simp only [map_sub, LinearMap.sub_apply]
      ring
  exact ⟨(Set.toFinite _).of_surjOn _ hbij.surjOn, hbij.ncard_eq.symm.trans hcnt⟩
end GlobalTheory.LoopC.GlueCount
