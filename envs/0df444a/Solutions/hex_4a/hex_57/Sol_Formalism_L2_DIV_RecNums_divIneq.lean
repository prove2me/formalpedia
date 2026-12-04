-- Prove2me | solution 1 for Formalism.L2.DIV.RecNums.divIneq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T11:29:45.455603+00:00
-- url     : https://prove2.me/submissions/193f3cbc-e1c3-47a2-83ba-fc3132d2cd36

import Mathlib
import Definitions.hex_bc.hex_82.Def_Formalism_LocalToGlobal_Divisibility_Inputs
import Definitions.hex_cc.hex_61.Def_Formalism_LocalToGlobal_Divisibility_LiftLatLemmas
import Definitions.hex_e5.hex_42.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefUse
import Definitions.hex_00.hex_f5.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefExample
import Definitions.hex_b3.hex_1c.Def_Formalism_LocalToGlobal_IndefiniteForms_QuadraticExampleRankThreePackage
import Definitions.hex_ba.hex_ac.Def_Formalism_QuotientMetricDivisors_ReductionLemmaZero
import Definitions.hex_fd.hex_0b.Def_Formalism_QuotientMetricDivisors_FinalW
import Definitions.hex_c7.hex_57.Def_Formalism_QuotientMetricDivisors_SixthReductionExplicit
import Definitions.hex_29.hex_6e.Def_Formalism_MirabolicMackeyTheory_MirabolicIsMackey
import Definitions.hex_72.hex_d7.Def_Formalism_DivisorInequality_BaseLevelBoundsWithCovolume
import Definitions.hex_9c.hex_95.Def_Formalism_DivisorInequality_DivisorInequalityProofs_EvenDegreeWeightBounds
import Definitions.hex_92.hex_13.Def_Formalism_BranchSandwichDivisors_ChainDenominatorCoupled
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_f3.hex_2b.Def_Formalism_LocalToGlobal_Columns_ToHLat
import Definitions.hex_af.hex_8b.Def_Formalism_ThetaSupremumBounds_GaussianShiftBounds_PerEmbeddingCoupledBound
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_e5.hex_52.Def_Formalism_LocalToGlobal_Divisibility_DivisionHeightBoundStatement
import Theorems.hex_21.hex_93.Thm_Formalism_L2_DIV_RecNums_L_nonneg
import Theorems.hex_ba.hex_87.Thm_Formalism_L2_DIV_RecNums_La_nonneg
import Theorems.hex_42.hex_cc.Thm_Formalism_L2_DIV_RecNums_Nn_ge
import Theorems.hex_77.hex_b3.Thm_Formalism_L2_DIV_RecNums_hu_eq
import Theorems.hex_5a.hex_15.Thm_Formalism_L2_DIV_RecNums_NcF_nonneg
import Theorems.hex_e3.hex_27.Thm_Formalism_L2_DIV_RecNums_NcF_spec
import Theorems.hex_98.hex_3c.Thm_Formalism_DivisionValues_divIneqRecord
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
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.DivisionValues Formalism.EigenvalueLevelCeiling Formalism.L2.Indef
open Formalism.LatticeIndexTer (ph)
variable {J Pl : Type} [Fintype J] [Fintype Pl] [DecidableEq Pl] (R : RecNums J Pl)
namespace Formalism.L2.DIV
namespace RecNums
theorem _root_.solution (muC mu0 Fo Lpass Eb : ℝ) (hC : muC ≤ mu0 + Lpass)
    (hM : mu0 ≤ (∑ j, ∑ ρ, R.pq j * R.w j ρ * R.logOm) + 2 * Fo + Eb)
    (hpass : Lpass ≤ 1 + R.C0 * (R.m * R.lam0)) (hEb : Eb ≤ R.errB) :
    muC + R.hu - 2 * Fo ≤ R.rhs := by
  have hf : 0 ≤ R.f := by linarith [R.p15]
  have hm : 0 ≤ R.m := by linarith [R.p14]
  have hN : 0 ≤ R.Nn := by linarith [R.Nn_ge]
  have hL := R.L_nonneg
  have hLa := R.La_nonneg
  have hη := R.p20
  have hS := R.p18
  have hb' := R.p34
  have hC0 : 0 ≤ R.C0 := by linarith [R.c1]
  have H := Formalism.DivisionValues.divIneqRecord J Pl R.TT muC mu0 Fo R.hu R.hA (∑ j, R.hX j) R.logT
    R.hB R.aT (fun j ρ => ∑ i, ph (R.ν j ρ i)) (fun j ρ => ∑ i, R.ν j ρ i) R.logH R.x R.eps R.L R.b R.a R.rd R.La R.B0 R.NcF
    R.m R.f R.k R.Nn R.S R.tt R.η R.w'' R.b' R.lam0 R.C0 R.ce Lpass Eb
    (R.m * (R.Ch * R.f * R.nV ^ 2 * R.Lp))
    (R.Ch * ((R.TT.card : ℝ) * R.b' * R.Nn + R.f * (R.m * R.η + R.S) * R.Nn + R.f * R.Nn ^ 2) * R.La)
    R.logOm (fun _ => R.Ch * R.f * R.Nn ^ 2 * (R.La + R.m ^ 3 * R.L)) R.pq R.w R.eE R.δ
    hC hM R.hu_eq (fun _ => le_refl _)
    (by
      simp only [RecNums.hX, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, R.p12]
      exact le_refl _)
    (le_refl _) R.weight_height_sum_le R.weight_sum_eq R.p1.le R.p2 R.p3 R.p4 R.p5 R.p6 R.p7 R.p8 R.p9 R.p10 R.NcF_nonneg
    R.p12 R.p13 R.p14 R.p15 R.p16 R.Nn_ge R.p18 R.p19 R.p20 R.p21 R.p22 R.p23 R.p24 R.p25 R.p26 R.p27 R.p28 R.p29
    R.p30 R.p31 R.p32 R.p33 R.c1 R.c2 hpass
    (by rw [R.NcF_spec]; have := hEb; unfold RecNums.errB at this; linarith)
    (fun _ => by
      have hX : 0 ≤ R.f * R.Nn ^ 2 * R.La + R.f * R.m ^ 3 * R.Nn ^ 2 * R.L := by positivity
      calc R.Ch * R.f * R.Nn ^ 2 * (R.La + R.m ^ 3 * R.L)
          = R.Ch * (R.f * R.Nn ^ 2 * R.La + R.f * R.m ^ 3 * R.Nn ^ 2 * R.L) := by ring
        _ ≤ R.C0 * (R.f * R.Nn ^ 2 * R.La + R.f * R.m ^ 3 * R.Nn ^ 2 * R.L) := mul_le_mul_of_nonneg_right R.c4 hX)
    (by
      have h1 : R.nV ^ 2 ≤ R.Nn ^ 2 := pow_le_pow_left₀ R.p36 R.p37 2
      have h2 : 0 ≤ R.Ch * R.Lp := mul_nonneg R.c3 R.p38
      have h3 : R.nV ^ 2 * (R.Ch * R.Lp) ≤ R.Nn ^ 2 * (R.C0 * R.La) :=
        mul_le_mul h1 R.c5 h2 (by positivity)
      have h4 : 0 ≤ R.m * R.f := mul_nonneg hm hf
      calc R.m * (R.Ch * R.f * R.nV ^ 2 * R.Lp) = R.m * R.f * (R.nV ^ 2 * (R.Ch * R.Lp)) := by ring
        _ ≤ R.m * R.f * (R.Nn ^ 2 * (R.C0 * R.La)) := mul_le_mul_of_nonneg_left h3 h4
        _ = R.C0 * R.m * R.f * R.Nn ^ 2 * R.La := by ring)
    (by
      have hY : 0 ≤ (R.TT.card : ℝ) * R.b' * R.Nn + R.f * (R.m * R.η + R.S) * R.Nn + R.f * R.Nn ^ 2 := by positivity
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right R.c4 hY) hLa)
    R.sE R.sδ
  rw [R.NcF_spec] at H
  unfold RecNums.rhs
  have e : R.x ^ R.eps * R.B0 + R.x ^ R.eps * R.Nc = R.x ^ R.eps * (R.B0 + R.Nc) := by ring
  rw [e] at H
  exact H
end RecNums
end Formalism.L2.DIV
