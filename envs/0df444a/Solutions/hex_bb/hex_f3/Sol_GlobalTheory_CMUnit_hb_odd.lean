-- Prove2me | solution 1 for GlobalTheory.CMUnit.hb_odd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T15:58:48.743134+00:00
-- url     : https://prove2.me/submissions/02ded967-1833-4169-bfc4-4d3f0a25b80f

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_0a.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DifferentiableSqTh
import Definitions.hex_30.hex_f5.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_EndInt
import Definitions.hex_33.hex_ff.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_PhNorm
import Definitions.hex_8e.hex_9d.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_SecondLogDerivativeUnique
import Definitions.hex_1c.hex_3b.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_ShiftAnalyticW
import Definitions.hex_13.hex_57.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_NormLeOneOfQuad
import Definitions.hex_10.hex_69.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_PhNormFromDatum
import Definitions.hex_f7.hex_b3.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_CurveSecondLogDerivative
import Definitions.hex_de.hex_cf.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_MulStableIntegral
import Definitions.hex_b4.hex_57.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_HasCMByStable
import Definitions.hex_38.hex_57.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_PairedSquareJets_CurveFormalFirstLevelHolds
import Definitions.hex_03.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsNormPrime
import Theorems.hex_da.hex_91.Thm_Formalism_ELL_FormalGroupPointsTorsion_key
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_ed.hex_1e.Thm_Formalism_FG_FormalGroupCoefficients_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_33.hex_3e.Thm_Formalism_G_LogP_hb0
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_3e.hex_6e.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_SO_hst
import Theorems.hex_08.hex_cd.Thm_Formalism_L2_Th1_A_IsDer_map_add
import Theorems.hex_a4.hex_46.Thm_Formalism_L2_Th1_A_IsDer_map_intCast
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_6d.hex_02.Thm_Formalism_L2_Th1_A_IsDer_map_pow
import Theorems.hex_a5.hex_de.Thm_Formalism_L2_Th1_A_IsDer_map_sub
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_94.hex_ac.Thm_Formalism_L2_Th1_B_Jets_key
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_db.hex_3d.Thm_Formalism_L2_Th1_E_AnaSysW_px_ptW
import Theorems.hex_f3.hex_36.Thm_Formalism_L2_Th1_E_TransW_Sim_symm
import Theorems.hex_b8.hex_d5.Thm_Formalism_L2_Th1_E_TransW_ptW_int
import Theorems.hex_75.hex_a3.Thm_Formalism_L2_Th1_E_ptWAdd
import Theorems.hex_3b.hex_5a.Thm_Formalism_L2_Th1_E_ptWZero
import Theorems.hex_48.hex_e5.Thm_Formalism_L2_Th1_F_LegendreModelEllipticTorsion_key
import Theorems.hex_26.hex_5b.Thm_Formalism_L2_Th1_F_hasCMByStable
import Theorems.hex_fd.hex_3e.Thm_Formalism_L2_Th1_F_isogenyP
import Theorems.hex_42.hex_2f.Thm_Formalism_L2_Th1_F_kerRepsExist
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_bc.hex_ce.Thm_Formalism_L2_Th1_Top_CalcPAux_sum_mem
import Theorems.hex_89.hex_a2.Thm_Formalism_L2_Th1_Top_OrthogonalGaussModelNormLemmas_norm_le_one_of_quad
import Theorems.hex_5e.hex_fd.Thm_Formalism_L2_Th1_Top_OrthogonalGaussModelNormLemmas_prod_bar
import Theorems.hex_86.hex_18.Thm_Formalism_LT_InvIntP_key
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_55.hex_01.Thm_Formalism_landauIteratedDerivatives_key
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
import Theorems.hex_5f.hex_b3.Thm_PI_RayBoundIQW_key
import Theorems.hex_fc.hex_e3.Thm_ReciprocityTheory_ChartRestriction_L1_Cg_symm
import Theorems.hex_ab.hex_b1.Thm_ReciprocityTheory_Coh_Cx_Hom_H_cls
import Theorems.hex_2d.hex_67.Thm_ReciprocityTheory_Coh_Cx_Hom_Z_apply
import Theorems.hex_3d.hex_fa.Thm_ReciprocityTheory_Coh_Cx_Hom_comp_f
import Theorems.hex_48.hex_80.Thm_ReciprocityTheory_Coh_Cx_Hom_id_H
import Theorems.hex_04.hex_b3.Thm_ReciprocityTheory_Coh_Cx_Hom_id_f
import Theorems.hex_01.hex_47.Thm_ReciprocityTheory_Coh_Cx_cls_add
import Theorems.hex_28.hex_14.Thm_ReciprocityTheory_Coh_Cx_cls_d
import Theorems.hex_e0.hex_0a.Thm_ReciprocityTheory_Coh_Cx_cls_eq_zero_iff
import Theorems.hex_a3.hex_f8.Thm_ReciprocityTheory_Coh_Cx_cls_neg
import Theorems.hex_e5.hex_0b.Thm_ReciprocityTheory_Coh_Cx_cls_smul
import Theorems.hex_5c.hex_d8.Thm_ReciprocityTheory_Coh_Cx_cls_sub
import Theorems.hex_72.hex_c2.Thm_ReciprocityTheory_Coh_Cx_cls_zero
import Theorems.hex_dc.hex_81.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_Herbrand_Tmap_mk
import Theorems.hex_e9.hex_b3.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_Herbrand_dHom_apply
import Theorems.hex_b1.hex_29.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_Herbrand_kerMap_coe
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
attribute [local simp] Formalism.L2.Th1.A.IsDer.toDerivation_apply
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply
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
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.H_cls
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.Z_apply
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.comp_f
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.id_H
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.id_f
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_add
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_d
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_eq_zero_iff
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_neg
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_smul
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_sub
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_zero
attribute [local simp] ReciprocityTheory.DiscreteGroups.LocalClassField.Herbrand.Tmap_mk
attribute [local simp] ReciprocityTheory.DiscreteGroups.LocalClassField.Herbrand.dHom_apply
attribute [local simp] ReciprocityTheory.DiscreteGroups.LocalClassField.Herbrand.kerMap_coe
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
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
noncomputable section
open GlobalTheory GlobalTheory.CMUnit
open Formalism.MainNotions.GL3Theta
namespace GlobalTheory.CMUnit
theorem _root_.solution (dK : ℕ) (L : PeriodPair) (hmod : dK % 4 = 3) (hCM : Formalism.L2.Th1.CM.HasCMBy dK L)
    (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (ι : ℂ ≃+* ℂ_[p]) (W : WeierstrassCurve ℂ_[p])
    (hU : Formalism.L2.Th1.E.Unif p L ι W) (hW : Formalism.L2.Th1.E.IntCurve W) (m n : ℤ)
    (hN : ¬ (p : ℤ) ∣ Formalism.L2.Th1.D.normInt dK m n) :
    ‖(ι ((m : ℂ) + (n : ℂ) * Formalism.L2.Th1.CM.omegaK dK) ^ 2 - 1) * (W.b₂ / 12)‖ ≤ 1 := by
  have hN0 : Formalism.L2.Th1.D.normInt dK m n ≠ 0 := fun h => hN (by rw [h]; exact dvd_zero _)
  set b : ℂ := (m : ℂ) + (n : ℂ) * Formalism.L2.Th1.CM.omegaK dK with hb
  set bb : ℂ := (m : ℂ) + (n : ℂ) * (1 - Formalism.L2.Th1.CM.omegaK dK) with hbb
  have hprodC : b * bb = ((Formalism.L2.Th1.D.normInt dK m n : ℤ) : ℂ) :=
    Formalism.L2.Th1.Top.OrthogonalGaussModelNormLemmas.prod_bar hmod m n
  have hb0 : b ≠ 0 := by
    intro h
    apply hN0
    have h' := hprodC
    rw [h, zero_mul] at h'
    exact_mod_cast h'.symm
  have hst : Formalism.L2.Th1.F.MulStable L b := (Formalism.L2.Th1.F.hasCMByStable dK L hCM m n).1
  have hstb : Formalism.L2.Th1.F.MulStable L bb := by
    have h := (Formalism.L2.Th1.F.hasCMByStable dK L hCM (m + n) (-n)).1
    have e : (((m + n : ℤ) : ℂ) + ((-n : ℤ) : ℂ) * Formalism.L2.Th1.CM.omegaK dK) = bb := by
      rw [hbb]; push_cast; ring
    rwa [e] at h
  obtain ⟨S, hS⟩ := Formalism.L2.Th1.F.kerRepsExist L b hb0 hst
  set t : ℂ := L.ω₁ / 2 with ht
  have ht0 : t ∉ L.lattice := L.ω₁_div_two_notMem_lattice
  have ht2 : 2 * t ∈ L.lattice := by
    rw [ht, mul_div_cancel₀ _ two_ne_zero]; exact L.ω₁_mem_lattice
  set Q : ℂ := t / b with hQ
  have hbQ : b * Q = t := by rw [hQ, mul_div_cancel₀ _ hb0]
  have hiso := Formalism.L2.Th1.F.isogenyP L b S hb0 hst hS Q (by rw [hbQ]; exact ht0)
  rw [hbQ] at hiso

  set M : ℕ := 2 * (Formalism.L2.Th1.D.normInt dK m n).natAbs with hM
  have hpM : ¬ p ∣ M := by
    intro h
    rcases (Nat.Prime.dvd_mul Fact.out).1 h with h2 | h2
    · exact hp2 ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).1 h2)
    · exact hN (Int.natCast_dvd.2 h2)
  have hMR : ∀ R : ℂ, (2 * (b * bb)) * R ∈ L.lattice → (M : ℂ) * R ∈ L.lattice := by
    intro R hR
    rw [hprodC] at hR
    rcases Int.natAbs_eq (Formalism.L2.Th1.D.normInt dK m n) with e | e
    · have hc : ((Formalism.L2.Th1.D.normInt dK m n : ℤ) : ℂ) = ((Formalism.L2.Th1.D.normInt dK m n).natAbs : ℂ) := by
        rw [← Int.cast_natCast, ← e]
      rw [hc] at hR
      have e2 : (M : ℂ) = 2 * ((Formalism.L2.Th1.D.normInt dK m n).natAbs : ℂ) := by rw [hM]; push_cast; ring
      rw [e2]; exact hR
    · have hc : ((Formalism.L2.Th1.D.normInt dK m n : ℤ) : ℂ) = -((Formalism.L2.Th1.D.normInt dK m n).natAbs : ℂ) := by
        rw [← Int.cast_natCast, ← Int.cast_neg, ← e]
      rw [hc] at hR
      have e2 : (M : ℂ) * R = -(2 * -((Formalism.L2.Th1.D.normInt dK m n).natAbs : ℂ) * R) := by rw [hM]; push_cast; ring
      rw [e2]; exact neg_mem hR
  have intR : ∀ R : ℂ, R ∉ L.lattice → (2 * (b * bb)) * R ∈ L.lattice →
      ι (L.weierstrassP R) - W.b₂ / 12 ∈ Formalism.G.unitBall ℂ_[p] := by
    intro R hR h
    have h1 := (Formalism.L2.Th1.E.TransW.ptW_int Formalism.L2.Th1.E.ptWAdd Formalism.L2.Th1.E.ptWZero hU hW R M hpM
      (hMR R h) hR).1
    rw [Formalism.L2.Th1.E.AnaSysW.px_ptW hU R hR] at h1
    exact h1
  have mt : (2 * (b * bb)) * t ∈ L.lattice := by
    have e : (2 * (b * bb)) * t = b * (bb * (2 * t)) := by ring
    rw [e]; exact hst _ (hstb _ ht2)
  have mQ : (2 * (b * bb)) * Q ∈ L.lattice := by
    have e : (2 * (b * bb)) * Q = bb * (2 * (b * Q)) := by ring
    rw [e, hbQ]; exact hstb _ ht2
  have mP : ∀ P ∈ S, (2 * (b * bb)) * P ∈ L.lattice := by
    intro P hP
    have h := (hS.1 P hP).1
    have e : (2 * (b * bb)) * P = bb * (b * P) + bb * (b * P) := by ring
    rw [e]; exact add_mem (hstb _ h) (hstb _ h)
  have nQ : Q ∉ L.lattice := by
    intro h; apply ht0; rw [← hbQ]; exact hst _ h
  have nQP : ∀ P ∈ S, Q + P ∉ L.lattice := by
    intro P hP h
    apply ht0
    have e : t = b * (Q + P) - b * P := by rw [← hbQ]; ring
    rw [e]; exact sub_mem (hst _ h) (hS.1 P hP).1
  have iT := intR t ht0 mt
  have iQ := intR Q nQ mQ
  have iP : ∀ P ∈ S, ι (L.weierstrassP P) - W.b₂ / 12 ∈ Formalism.G.unitBall ℂ_[p] :=
    fun P hP => intR P (hS.1 P hP).2 (mP P hP)
  have iQP : ∀ P ∈ S, ι (L.weierstrassP (Q + P)) - W.b₂ / 12 ∈ Formalism.G.unitBall ℂ_[p] := by
    intro P hP
    refine intR (Q + P) (nQP P hP) ?_
    rw [mul_add]; exact add_mem mQ (mP P hP)

  have hbI : ι b ∈ Formalism.G.unitBall ℂ_[p] := by
    have hs : ι b + ι bb = ((2 * m + n : ℤ) : ℂ_[p]) := by
      rw [← map_add, hb, hbb]
      have e : ((m : ℂ) + (n : ℂ) * Formalism.L2.Th1.CM.omegaK dK) +
          ((m : ℂ) + (n : ℂ) * (1 - Formalism.L2.Th1.CM.omegaK dK)) = ((2 * m + n : ℤ) : ℂ) := by
        push_cast; ring
      rw [e, map_intCast]
    have hp : ι b * ι bb = ((Formalism.L2.Th1.D.normInt dK m n : ℤ) : ℂ_[p]) := by
      rw [← map_mul, hprodC, map_intCast]
    exact Formalism.L2.Th1.Top.OrthogonalGaussModelNormLemmas.norm_le_one_of_quad hs hp
      (IsUltrametricDist.norm_intCast_le_one ℂ_[p] _)

  have hi := congrArg ι hiso
  simp only [map_mul, map_pow, map_add, map_sum, map_sub] at hi
  have key : (ι b ^ 2 - 1) * (W.b₂ / 12) =
      (ι (L.weierstrassP Q) - W.b₂ / 12) +
        ∑ P ∈ S, ((ι (L.weierstrassP (Q + P)) - W.b₂ / 12) - (ι (L.weierstrassP P) - W.b₂ / 12)) -
        ι b ^ 2 * (ι (L.weierstrassP t) - W.b₂ / 12) := by
    have e : ∑ P ∈ S, ((ι (L.weierstrassP (Q + P)) - W.b₂ / 12) - (ι (L.weierstrassP P) - W.b₂ / 12)) =
        ∑ P ∈ S, (ι (L.weierstrassP (Q + P)) - ι (L.weierstrassP P)) :=
      Finset.sum_congr rfl (fun _ _ => by ring)
    rw [e]
    linear_combination hi
  have hmem : (ι b ^ 2 - 1) * (W.b₂ / 12) ∈ Formalism.G.unitBall ℂ_[p] := by
    rw [key]
    refine sub_mem (add_mem iQ (Subring.sum_mem _ fun P hP => sub_mem (iQP P hP) (iP P hP)))
      (mul_mem (pow_mem hbI 2) iT)
  exact hmem
end GlobalTheory.CMUnit
