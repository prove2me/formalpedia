-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.SSC.second_shift_constant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T00:36:29.784593+00:00
-- url     : https://prove2.me/submissions/918f3dd8-6259-4480-9c46-11ee64efe2d8

import Definitions.hex_94.hex_1b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTSSTr
import Definitions.hex_a3.hex_31.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTConnGauge
import Definitions.hex_22.hex_3b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGenTransferFn
import Definitions.hex_2f.hex_1a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_EulerZetaGammaInvIdentity
import Definitions.hex_7e.hex_ce.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTSSConst
import Theorems.hex_5e.hex_a2.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_SSC_const_of_wirt
import Theorems.hex_94.hex_e8.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_SSC_vl_sub
import Theorems.hex_2d.hex_d1.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_SSC_vl_kap
import Theorems.hex_2f.hex_08.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_SSC_vl_fn
import Theorems.hex_2c.hex_e5.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_SSC_vl_nab
import Theorems.hex_33.hex_43.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_SSC_vl_SS
import Theorems.hex_fe.hex_8c.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_SSC_up_pred
import Theorems.hex_ad.hex_0b.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_SSC_sum_delta
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_be.hex_f8.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_star
import Theorems.hex_05.hex_dd.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_SSTr_exists_tr
import Theorems.hex_a6.hex_77.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_dzQ_apply
import Theorems.hex_c7.hex_cf.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_dzbQ_apply
import Theorems.hex_e0.hex_53.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_fnZ_val
import Theorems.hex_3d.hex_b0.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_wirt_fnZ_zb
import Theorems.hex_6f.hex_f9.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_wirtinger_derivative_fibre_function
import Theorems.hex_5b.hex_88.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_star
import Theorems.hex_28.hex_7e.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_congr
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_06.hex_28.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_congr
import Theorems.hex_23.hex_06.Thm_Formalism_FourierDecayAlt_P_Mx4_aC_up
import Theorems.hex_28.hex_d5.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_congr
import Theorems.hex_74.hex_d0.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_congr
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext
import Theorems.hex_2e.hex_d1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ext
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_d9.hex_23.Thm_Formalism_FourierDecayAlt_P_Qx7_WD_congr
import Theorems.hex_86.hex_95.Thm_Formalism_FourierDecayAlt_P_S3x7_border_cc
import Theorems.hex_e1.hex_f0.Thm_Formalism_FourierDecayAlt_P_S3x7_border_cl
import Theorems.hex_9f.hex_a9.Thm_Formalism_FourierDecayAlt_P_S3x7_border_lc
import Theorems.hex_9a.hex_eb.Thm_Formalism_FourierDecayAlt_P_S3x7_border_ll
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_36.hex_1d.Thm_PI_QnWCellW_cN_val
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_first_eq_one
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_last_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_first_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_last
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_F
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_L
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_res
attribute [local simp] Formalism.FourierDecayAlt.P.S3x7.border_cc
attribute [local simp] Formalism.FourierDecayAlt.P.S3x7.border_cl
attribute [local simp] Formalism.FourierDecayAlt.P.S3x7.border_lc
attribute [local simp] Formalism.FourierDecayAlt.P.S3x7.border_ll
attribute [local simp] PI.QnWCellW.cN_val



set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.Gauge Formalism.FourierDecayAlt.P.CutMP.Gauge.GC Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.SSC
noncomputable section
open Formalism.FourierDecayAlt.P.CutMP.Gauge Formalism.FourierDecayAlt.P.CutMP.Gauge.GC
set_option maxHeartbeats 1000000
namespace Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.SSC
theorem _root_.solution : GTSSConst := by
  intro Wp Wq _ _ _ _ _ _ P Bs X d hH e he hk hn s t hst hSL l hl ρ' ρ0
  classical
  have hpl : Q.IsPlace P Bs.z Bs.z' Bs.π Bs.π' := hH.1
  have hk2 : 2 ≤ P.k := hH.2.1
  have hAL := hH.2.2.2.1
  have hS := hH.2.2.2.2.1
  have hR := hH.2.2.2.2.2.1
  have hTT : 0 < P.TT := mul_pos hpl.1.T_pos hpl.1.T'_pos
  have pm : ∀ x y : Q.Pr (Q.RadSp P.k P.r Bs.z Bs.z' Bs.π Bs.π'), (x * y).1 = x.1 * y.1 := fun _ _ => rfl
  have ps : ∀ x y : Q.Pr (Q.RadSp P.k P.r Bs.z Bs.z' Bs.π Bs.π'), (x - y).1 = x.1 - y.1 := fun _ _ => rfl

  obtain ⟨U, hU, -⟩ := SSTr.exists_tr P Bs hpl hk2 e he
    (fun σ => fnZ P (fun _ => if σ = ρ0 then (1 : ℂ) else 0))
  have hUt : ∀ σ, trR P Bs e U σ = fnZ P (fun _ => if σ = ρ0 then (1 : ℂ) else 0) := fun σ => congrFun hU σ
  have hUv : ∀ σ q, vl P Bs e U σ q = if σ = ρ0 then 1 else 0 := by
    intro σ q; unfold vl; rw [hUt σ]; exact fnZ_val P contDiffOn_const q
  have hdU : ∀ σ (q : MA.Qp P.r P.TT), (dzQ P (trR P Bs e U σ) : MA.Qp P.r P.TT → ℂ) q = 0 ∧
      (dzbQ P (trR P Bs e U σ) : MA.Qp P.r P.TT → ℂ) q = 0 := by
    intro σ q
    rw [hUt σ]
    refine ⟨?_, ?_⟩
    · rw [dzQ_apply P hTT.le, wirtinger_derivative_fibre_function P contDiffOn_const q]; simp [NF.dZ]
    · rw [dzbQ_apply P hTT.le, wirt_fnZ_zb P contDiffOn_const q]; simp [NF.dZb]
  have hfn := fun Φ ρ q => vl_fn P Bs X d hH e Φ ρ q
  have hnb := fun Φ ρ q => vl_nab P Bs d e hn Φ ρ q
  have hss := fun Φ ρ q => vl_SS P Bs d e s t hst hSL hl Φ ρ q

  have hNU : ∀ σ (q : MA.Qp P.r P.TT), vl P Bs e (d.L.nab.1 U) σ q = if σ = ρ0 then
      (M.aC P σ : ℂ) * (star q.1.2 * (((Complex.normSq q.1.2 : ℂ) - (P.TT : ℂ))⁻¹ * 1)) else 0 := by
    intro σ q
    rw [(hnb U σ q).1, (hdU σ q).1, hUv]
    split_ifs <;> simp
  have hNsU : ∀ σ (q : MA.Qp P.r P.TT), vl P Bs e (d.L.nabs.1 U) σ q = if σ = ρ0 then
      (M.aC P σ : ℂ) * (q.1.2 * (((Complex.normSq q.1.2 : ℂ) - (P.TT : ℂ))⁻¹ * 1)) else 0 := by
    intro σ q
    rw [(hnb U σ q).2, (hdU σ q).2, hUv]
    split_ifs <;> simp
  have hGZU : ∀ σ (q : MA.Qp P.r P.TT), vl P Bs e (d.L.GGi.1 (d.L.ζ.1 U)) σ q = if σ = ρ0 then
      ((Complex.normSq q.1.2 : ℂ) - (P.TT : ℂ))⁻¹ * (q.1.2 * 1) else 0 := by
    intro σ q
    rw [(hfn _ σ q).2.2, (hfn U σ q).1, hUv]
    split_ifs <;> simp
  have hGZbU : ∀ σ (q : MA.Qp P.r P.TT), vl P Bs e (d.L.GGi.1 (d.L.ζb.1 U)) σ q = if σ = ρ0 then
      ((Complex.normSq q.1.2 : ℂ) - (P.TT : ℂ))⁻¹ * (star q.1.2 * 1) else 0 := by
    intro σ q
    rw [(hfn _ σ q).2.2, (hfn U σ q).2.1, hUv]
    split_ifs <;> simp

  have hVeq : trR P Bs e ((d.SS l).1 U) ρ' = fnZ P (s l ρ' ρ0) := by
    apply Subtype.ext; funext q
    show vl P Bs e ((d.SS l).1 U) ρ' q = _
    rw [(hss U ρ' q).1, fnZ_val P (hst l ρ' ρ0).1 q]
    simp only [hUv, sum_delta, mul_one]
  have hWeq : trR P Bs e ((star (d.SS l)).1 U) ρ' = fnZ P (t l ρ' ρ0) := by
    apply Subtype.ext; funext q
    show vl P Bs e ((star (d.SS l)).1 U) ρ' q = _
    rw [(hss U ρ' q).2, fnZ_val P (hst l ρ' ρ0).2 q]
    simp only [hUv, sum_delta, mul_one]
  have hVv : ∀ q, vl P Bs e ((d.SS l).1 U) ρ' q = s l ρ' ρ0 q.1.2 := by
    intro q; unfold vl; rw [hVeq]; exact fnZ_val P (hst l ρ' ρ0).1 q
  have hWv : ∀ q, vl P Bs e ((star (d.SS l)).1 U) ρ' q = t l ρ' ρ0 q.1.2 := by
    intro q; unfold vl; rw [hWeq]; exact fnZ_val P (hst l ρ' ρ0).2 q
  have hVd : ∀ q : MA.Qp P.r P.TT, (dzQ P (trR P Bs e ((d.SS l).1 U) ρ') : MA.Qp P.r P.TT → ℂ) q =
      NF.dZ (s l ρ' ρ0) q.1.2 ∧
      (dzbQ P (trR P Bs e ((d.SS l).1 U) ρ') : MA.Qp P.r P.TT → ℂ) q = NF.dZb (s l ρ' ρ0) q.1.2 := by
    intro q; rw [hVeq]
    exact ⟨(dzQ_apply P hTT.le _ q).trans (wirtinger_derivative_fibre_function P (hst l ρ' ρ0).1 q),
      (dzbQ_apply P hTT.le _ q).trans (wirt_fnZ_zb P (hst l ρ' ρ0).1 q)⟩
  have hWd : ∀ q : MA.Qp P.r P.TT, (dzQ P (trR P Bs e ((star (d.SS l)).1 U) ρ') : MA.Qp P.r P.TT → ℂ) q =
      NF.dZ (t l ρ' ρ0) q.1.2 ∧
      (dzbQ P (trR P Bs e ((star (d.SS l)).1 U) ρ') : MA.Qp P.r P.TT → ℂ) q = NF.dZb (t l ρ' ρ0) q.1.2 := by
    intro q; rw [hWeq]
    exact ⟨(dzQ_apply P hTT.le _ q).trans (wirtinger_derivative_fibre_function P (hst l ρ' ρ0).2 q),
      (dzbQ_apply P hTT.le _ q).trans (wirt_fnZ_zb P (hst l ρ' ρ0).2 q)⟩

  have hrel := hR.2.2.2.2.1 l hl
  have hGi : star d.L.GGi = d.L.GGi := by rw [hAL.2.2.2.2.2.2.2.2.2.2.2.1]; rfl
  have hZb : star d.L.ζb = d.L.ζ := by rw [← hS.1, star_star]
  have hNs : star d.L.nabs = d.L.nab := by rw [← hS.2.1, star_star]
  have E1 : d.L.nab.1 ((d.SS l).1 U) = (d.SS l).1 (d.L.nab.1 U) - d.L.ζb.1 (d.L.GGi.1 ((d.SS l).1 U)) := by
    have h := congrArg (fun x : Q.Pr (Q.RadSp P.k P.r Bs.z Bs.z' Bs.π Bs.π') => x.1 U) hrel.1
    simp only [pm, ps, Module.End.mul_apply, LinearMap.sub_apply] at h
    exact h
  have E2 : d.L.nabs.1 ((d.SS l).1 U) = (d.SS l).1 (d.L.nabs.1 U) - d.L.ζ.1 (d.L.GGi.1 ((d.SS l).1 U)) := by
    have h := congrArg (fun x : Q.Pr (Q.RadSp P.k P.r Bs.z Bs.z' Bs.π Bs.π') => x.1 U) hrel.2
    simp only [pm, ps, Module.End.mul_apply, LinearMap.sub_apply] at h
    exact h
  have F1 : (star (d.SS l)).1 (d.L.nabs.1 U) =
      d.L.nabs.1 ((star (d.SS l)).1 U) - (star (d.SS l)).1 (d.L.GGi.1 (d.L.ζ.1 U)) := by
    have h0 := congrArg star hrel.1
    rw [star_mul, star_sub, star_mul, star_mul, star_mul, hS.2.1, hGi, hZb] at h0
    have h := congrArg (fun x : Q.Pr (Q.RadSp P.k P.r Bs.z Bs.z' Bs.π Bs.π') => x.1 U) h0
    simp only [pm, ps, Module.End.mul_apply, LinearMap.sub_apply] at h
    exact h
  have F2 : (star (d.SS l)).1 (d.L.nab.1 U) =
      d.L.nab.1 ((star (d.SS l)).1 U) - (star (d.SS l)).1 (d.L.GGi.1 (d.L.ζb.1 U)) := by
    have h0 := congrArg star hrel.2
    rw [star_mul, star_sub, star_mul, star_mul, star_mul, hNs, hGi, hS.1] at h0
    have h := congrArg (fun x : Q.Pr (Q.RadSp P.k P.r Bs.z Bs.z' Bs.π Bs.π') => x.1 U) h0
    simp only [pm, ps, Module.End.mul_apply, LinearMap.sub_apply] at h
    exact h

  have hDs : ∀ q : MA.Qp P.r P.TT, M.Up P l ρ0 ρ' →
      NF.dZ (s l ρ' ρ0) q.1.2 = 0 ∧ NF.dZb (s l ρ' ρ0) q.1.2 = 0 := by
    intro q hup
    have ha : (M.aC P ρ' : ℂ) = (M.aC P ρ0 : ℂ) - 1 := by
      rw [Mx4.aC_up P l hl ρ0 ρ' hup]; push_cast; ring
    have V1 := congrArg (fun Φ => vl P Bs e Φ ρ' q) E1
    have V2 := congrArg (fun Φ => vl P Bs e Φ ρ' q) E2
    try simp only at V1 V2
    rw [vl_sub P Bs hpl hk2 e he, (hnb ((d.SS l).1 U) ρ' q).1, (hss (d.L.nab.1 U) ρ' q).1,
      (hfn (d.L.GGi.1 ((d.SS l).1 U)) ρ' q).2.1, (hfn ((d.SS l).1 U) ρ' q).2.2, (hVd q).1, hVv] at V1
    rw [vl_sub P Bs hpl hk2 e he, (hnb ((d.SS l).1 U) ρ' q).2, (hss (d.L.nabs.1 U) ρ' q).1,
      (hfn (d.L.GGi.1 ((d.SS l).1 U)) ρ' q).1, (hfn ((d.SS l).1 U) ρ' q).2.2, (hVd q).2, hVv] at V2
    simp only [hNU, hNsU, mul_ite, mul_zero, mul_one, Finset.sum_ite_eq', Finset.mem_univ, if_true] at V1 V2
    constructor
    · linear_combination V1 - (star q.1.2 * ((Complex.normSq q.1.2 : ℂ) - (P.TT : ℂ))⁻¹ * s l ρ' ρ0 q.1.2) * ha
    · linear_combination -V2 + (q.1.2 * ((Complex.normSq q.1.2 : ℂ) - (P.TT : ℂ))⁻¹ * s l ρ' ρ0 q.1.2) * ha
  have hDt : ∀ q : MA.Qp P.r P.TT, M.Up P l ρ' ρ0 →
      NF.dZ (t l ρ' ρ0) q.1.2 = 0 ∧ NF.dZb (t l ρ' ρ0) q.1.2 = 0 := by
    intro q hup
    have ha : (M.aC P ρ0 : ℂ) = (M.aC P ρ' : ℂ) - 1 := by
      rw [Mx4.aC_up P l hl ρ' ρ0 hup]; push_cast; ring
    have W1 := congrArg (fun Φ => vl P Bs e Φ ρ' q) F1
    have W2 := congrArg (fun Φ => vl P Bs e Φ ρ' q) F2
    try simp only at W1 W2
    rw [vl_sub P Bs hpl hk2 e he, (hss (d.L.nabs.1 U) ρ' q).2, (hnb ((star (d.SS l)).1 U) ρ' q).2,
      (hss (d.L.GGi.1 (d.L.ζ.1 U)) ρ' q).2, (hWd q).2, hWv] at W1
    rw [vl_sub P Bs hpl hk2 e he, (hss (d.L.nab.1 U) ρ' q).2, (hnb ((star (d.SS l)).1 U) ρ' q).1,
      (hss (d.L.GGi.1 (d.L.ζb.1 U)) ρ' q).2, (hWd q).1, hWv] at W2
    simp only [hNU, hNsU, hGZU, hGZbU, mul_ite, mul_zero, mul_one, Finset.sum_ite_eq', Finset.mem_univ,
      if_true] at W1 W2
    constructor
    · linear_combination -W2 + (t l ρ' ρ0 q.1.2 * star q.1.2 * ((Complex.normSq q.1.2 : ℂ) - (P.TT : ℂ))⁻¹) * ha
    · linear_combination W1 - (t l ρ' ρ0 q.1.2 * q.1.2 * ((Complex.normSq q.1.2 : ℂ) - (P.TT : ℂ))⁻¹) * ha

  have hZs : ∀ q : MA.Qp P.r P.TT, ¬ M.Up P l ρ0 ρ' → s l ρ' ρ0 q.1.2 = 0 := by
    intro q hup
    let f : M.Ty P → ℂ := fun σ => if σ = ρ0 then 1 else 0
    let g : M.Ty P → ℂ := fun τ => if M.Up P l ρ0 τ then 1 else 0
    have hfg : ∀ σ τ, M.Up P l σ τ → g τ = f σ := by
      intro σ τ hστ
      by_cases h : σ = ρ0
      · subst h; simp [f, g, hστ]
      · have : ¬ M.Up P l ρ0 τ := fun h' => h (up_pred hστ h')
        simp [f, g, h, this]
    have h0 := hR.2.2.2.1 l f g hfg
    have h := congrArg (fun x : Q.Pr (Q.RadSp P.k P.r Bs.z Bs.z' Bs.π Bs.π') => vl P Bs e (x.1 U) ρ' q) h0
    simp only [pm, Module.End.mul_apply] at h
    rw [vl_kap P Bs d e hk, hVv, (hss _ ρ' q).1] at h
    simp only [vl_kap P Bs d e hk, hUv, f, g, hup, if_false, zero_mul] at h
    have hdd : ∀ x : M.Ty P, ((if x = ρ0 then (1 : ℂ) else 0) * if x = ρ0 then (1 : ℂ) else 0) =
        if x = ρ0 then 1 else 0 := by
      intro x; split_ifs <;> simp
    simp only [hdd, sum_delta, mul_one] at h
    exact h.symm
  have hZt : ∀ q : MA.Qp P.r P.TT, ¬ M.Up P l ρ' ρ0 → t l ρ' ρ0 q.1.2 = 0 := by
    intro q hup
    let f : M.Ty P → ℂ := fun σ => if σ = ρ' then 1 else 0
    let g : M.Ty P → ℂ := fun τ => if M.Up P l ρ' τ then 1 else 0
    have hfg : ∀ σ τ, M.Up P l σ τ → g τ = f σ := by
      intro σ τ hστ
      by_cases h : σ = ρ'
      · subst h; simp [f, g, hστ]
      · have : ¬ M.Up P l ρ' τ := fun h' => h (up_pred hστ h')
        simp [f, g, h, this]
    have h0 := congrArg star (hR.2.2.2.1 l f g hfg)
    have hsg : star (d.κ g) = d.κ g := by
      rw [hR.1]; congr 1; funext τ; simp only [g]; split_ifs <;> simp
    have hsf : star (d.κ f) = d.κ f := by
      rw [hR.1]; congr 1; funext τ; simp only [f]; split_ifs <;> simp
    rw [star_mul, star_mul, hsg, hsf] at h0
    have h := congrArg (fun x : Q.Pr (Q.RadSp P.k P.r Bs.z Bs.z' Bs.π Bs.π') => vl P Bs e (x.1 U) ρ' q) h0
    simp only [pm, Module.End.mul_apply] at h
    rw [vl_kap P Bs d e hk, hWv, (hss _ ρ' q).2] at h
    simp only [vl_kap P Bs d e hk, hUv, f, g, hup, if_false, if_true] at h
    simp only [mul_ite, mul_zero, mul_one, Finset.sum_ite_eq', Finset.mem_univ, if_true, ite_mul, zero_mul,
      one_mul] at h
    exact h.symm.trans (by simp [hup])

  let qOf : ∀ ζ ∈ Ann P, MA.Qp P.r P.TT := fun ζ hζ => ⟨((fun _ => (1 : ℂ)), ζ), ⟨fun _ => one_ne_zero, hζ⟩⟩
  have hCs : ∃ C : ℂ, ∀ ζ ∈ Ann P, s l ρ' ρ0 ζ = C := by
    by_cases hup : M.Up P l ρ0 ρ'
    · exact const_of_wirt P hTT (hst l ρ' ρ0).1 fun ζ hζ => hDs (qOf ζ hζ) hup
    · exact ⟨0, fun ζ hζ => hZs (qOf ζ hζ) hup⟩
  have hCt : ∃ D : ℂ, ∀ ζ ∈ Ann P, t l ρ' ρ0 ζ = D := by
    by_cases hup : M.Up P l ρ' ρ0
    · exact const_of_wirt P hTT (hst l ρ' ρ0).2 fun ζ hζ => hDt (qOf ζ hζ) hup
    · exact ⟨0, fun ζ hζ => hZt (qOf ζ hζ) hup⟩
  obtain ⟨C, hC⟩ := hCs
  obtain ⟨D, hD⟩ := hCt
  exact ⟨C, D, fun ζ hζ => ⟨hC ζ hζ, hD ζ hζ⟩⟩
end Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.SSC
