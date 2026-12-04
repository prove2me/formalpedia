-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P5.HerC.jfCptLocAll
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T17:44:14.232154+00:00
-- url     : https://prove2.me/submissions/61f0ab5a-76ee-4aea-a76a-6be1474e0fed

import Definitions.hex_92.hex_46.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OpLEqZeroOfEventually
import Definitions.hex_48.hex_ef.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_GroupFactorizationHolds
import Definitions.hex_03.hex_28.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CompactGroupHaarExists
import Definitions.hex_d0.hex_47.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OppositeWeylSubgroupClosed
import Definitions.hex_23.hex_14.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RegularisedPairingViaPhase
import Definitions.hex_4f.hex_94.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TheoremPIntegralOfPlaces
import Definitions.hex_6f.hex_90.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ThmPActualCptOfStepForm
import Theorems.hex_31.hex_cd.Thm_Formalism_FourierDecayAlt_P5_HerC_pc_continuous
import Theorems.hex_6f.hex_0d.Thm_Formalism_FourierDecayAlt_P5_HerC_pc_ne_zero
import Theorems.hex_52.hex_cf.Thm_Formalism_FourierDecayAlt_P5_HerC_dmin_wCell
import Theorems.hex_ad.hex_a6.Thm_Formalism_FourierDecayAlt_P5_HerB_isCompact_zeta_le
import Theorems.hex_39.hex_0a.Thm_Formalism_FourierDecayAlt_P5_pr_add_fst
import Theorems.hex_fc.hex_b0.Thm_Formalism_FourierDecayAlt_P5_pr_add_snd
import Theorems.hex_8d.hex_2d.Thm_Formalism_FourierDecayAlt_P5_pr_alg_fst
import Theorems.hex_ad.hex_f7.Thm_Formalism_FourierDecayAlt_P5_pr_alg_snd
import Theorems.hex_a6.hex_6c.Thm_Formalism_FourierDecayAlt_P5_pr_mul_fst
import Theorems.hex_be.hex_21.Thm_Formalism_FourierDecayAlt_P5_pr_mul_snd
import Theorems.hex_fd.hex_e9.Thm_Formalism_FourierDecayAlt_P5_pr_one_fst
import Theorems.hex_d0.hex_7b.Thm_Formalism_FourierDecayAlt_P5_pr_one_snd
import Theorems.hex_fb.hex_55.Thm_Formalism_FourierDecayAlt_P5_radSp_zero_off
import Theorems.hex_2f.hex_c3.Thm_Formalism_FourierDecayAlt_P_B2x3_haarW
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_01.hex_9f.Thm_Formalism_FourierDecayAlt_P_B2x9_swap
import Theorems.hex_ae.hex_c5.Thm_Formalism_FourierDecayAlt_P_B5_haar_sigmaFinite
import Theorems.hex_ea.hex_ee.Thm_Formalism_FourierDecayAlt_P_B6_haar_sigmaFinite
import Theorems.hex_14.hex_fc.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_Pr_mono
import Theorems.hex_d3.hex_b3.Thm_Formalism_FourierDecayAlt_P_JCx1_contDiff_Dmin
import Theorems.hex_a2.hex_f2.Thm_Formalism_FourierDecayAlt_P_JFxE_Rep_mono
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_a2.hex_8f.Thm_Formalism_FourierDecayAlt_P_Mx3_mono
import Theorems.hex_c1.hex_4c.Thm_Formalism_FourierDecayAlt_P_Mx4_mono
import Theorems.hex_a2.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_prod
import Theorems.hex_9a.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_prod
import Theorems.hex_35.hex_ec.Thm_Formalism_FourierDecayAlt_P_Mx8_z_mem
import Theorems.hex_9e.hex_93.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CD_comp
import Theorems.hex_e0.hex_58.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B5
import Theorems.hex_b1.hex_28.Thm_Formalism_FourierDecayAlt_P_NormBallVolumes_one_mem
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_cc.hex_c7.Thm_Formalism_FourierDecayAlt_P_Qx3_wlist_glev
import Theorems.hex_58.hex_ec.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Good_comp
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_8c.hex_3d.Thm_Formalism_FourierDecayAlt_P_Qx7_AllP_mono
import Theorems.hex_b3.hex_dc.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_R1_haar_sigmaFinite
import Theorems.hex_e7.hex_66.Thm_Formalism_FourierDecayAlt_P_Ux5_EB_mono
import Theorems.hex_80.hex_89.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_Orb_hsq
import Theorems.hex_df.hex_dc.Thm_Formalism_FourierDecayAlt_P_unipotent_radical_closed
import Theorems.hex_6e.hex_4b.Thm_Formalism_FourierDecayAlt_P_unitary_group_closed
import Theorems.hex_db.hex_b0.Thm_Formalism_FourierDecayAlt_P_weyl_subgroup_closed
import Theorems.hex_a5.hex_f4.Thm_Formalism_FourierDecayAlt_Q_EabGlW_hsq
import Theorems.hex_67.hex_56.Thm_Formalism_QuantumDeterminants_diagonal_inverse_holds
import Theorems.hex_8d.hex_d6.Thm_P2M_Formalism_FourierDecayAlt_P5_mkPair_fst__c1fc473b1221
import Theorems.hex_bd.hex_29.Thm_P2M_Formalism_FourierDecayAlt_P5_mkPair_snd__1d131e24d74e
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
attribute [local simp] Formalism.FourierDecayAlt.P5.pr_add_fst
attribute [local simp] Formalism.FourierDecayAlt.P5.pr_add_snd
attribute [local simp] Formalism.FourierDecayAlt.P5.pr_alg_fst
attribute [local simp] Formalism.FourierDecayAlt.P5.pr_alg_snd
attribute [local simp] Formalism.FourierDecayAlt.P5.pr_mul_fst
attribute [local simp] Formalism.FourierDecayAlt.P5.pr_mul_snd
attribute [local simp] Formalism.FourierDecayAlt.P5.pr_one_fst
attribute [local simp] Formalism.FourierDecayAlt.P5.pr_one_snd
attribute [local simp] P2M_Formalism_FourierDecayAlt_P5_mkPair_fst__c1fc473b1221
attribute [local simp] P2M_Formalism_FourierDecayAlt_P5_mkPair_snd__1d131e24d74e
attribute [local simp] PI.QnWCellW.cN_val



set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P5.HerC
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P5.HerA Formalism.FourierDecayAlt.P5.HerB
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace Formalism.FourierDecayAlt.P5.HerC
theorem _root_.solution : JFCptLocAll := by
  intro Wp Wq _ _ _ _ _ _ P z z' π π' D F Φ _hP hz hz' hπ hπ' hF hΦ
  subst hz hz' hπ hπ'
  obtain ⟨⟨_, ε, hε, hG⟩, hC⟩ := hF
  have hW := Formalism.FourierDecayAlt.P.weyl_subgroup_closed P.k P.r
  have hN := Formalism.FourierDecayAlt.P.unipotent_radical_closed P.k P.r
  have hGV := Formalism.FourierDecayAlt.P.unitary_group_closed P.k P.r
  have := Formalism.FourierDecayAlt.P.B5.haar_sigmaFinite D.haarW
  have := Formalism.FourierDecayAlt.P.B5.haar_sigmaFinite D.haarN
  have := Formalism.FourierDecayAlt.P.B5.haar_sigmaFinite D.haarW'

  have hcont : Continuous (fun h : Mx P.k P.r => Dmin P.k P.r D.z D.z' h (Fin.last (P.r + 1))) :=
    (Formalism.FourierDecayAlt.P.JCx1.contDiff_Dmin D.z D.z' (Fin.last (P.r + 1))).continuous
  obtain ⟨R0, hR0⟩ := hC.isCompact.exists_bound_of_continuousOn hcont.continuousOn

  have hae : ∀ᵐ (p : (Mt P.k P.r × Mt P.k P.r) × (Mt P.k P.r × Mt P.k P.r)) ∂((D.μW.prod D.μN).prod (D.μW'.prod D.μN)),
      (Matrix.of p.1.1 ∈ UWset P.k P.r D.z ∧ Matrix.of p.1.2 ∈ Formalism.QuantumDeterminants.Nset P.k P.r) ∧
        (Matrix.of p.2.1 ∈ UWset P.k P.r D.z' ∧ Matrix.of p.2.2 ∈ Formalism.QuantumDeterminants.Nset P.k P.r) := by
    have hw : ∀ᵐ (a : Mt P.k P.r) ∂D.μW, Matrix.of a ∈ UWset P.k P.r D.z :=
      (measure_eq_zero_iff_ae_notMem.1 D.haarW.conc).mono fun a ha => not_not.1 ha
    have hn : ∀ᵐ (a : Mt P.k P.r) ∂D.μN, Matrix.of a ∈ Formalism.QuantumDeterminants.Nset P.k P.r :=
      (measure_eq_zero_iff_ae_notMem.1 D.haarN.conc).mono fun a ha => not_not.1 ha
    have hw' : ∀ᵐ (a : Mt P.k P.r) ∂D.μW', Matrix.of a ∈ UWset P.k P.r D.z' :=
      (measure_eq_zero_iff_ae_notMem.1 D.haarW'.conc).mono fun a ha => not_not.1 ha
    have h1 : ∀ᵐ (q : Mt P.k P.r × Mt P.k P.r) ∂(D.μW.prod D.μN), Matrix.of q.1 ∈ UWset P.k P.r D.z ∧ Matrix.of q.2 ∈ Formalism.QuantumDeterminants.Nset P.k P.r :=
      (Measure.quasiMeasurePreserving_fst.ae hw).and (Measure.quasiMeasurePreserving_snd.ae hn)
    have h2 : ∀ᵐ (q : Mt P.k P.r × Mt P.k P.r) ∂(D.μW'.prod D.μN), Matrix.of q.1 ∈ UWset P.k P.r D.z' ∧ Matrix.of q.2 ∈ Formalism.QuantumDeterminants.Nset P.k P.r :=
      (Measure.quasiMeasurePreserving_fst.ae hw').and (Measure.quasiMeasurePreserving_snd.ae hn)
    exact (Measure.quasiMeasurePreserving_fst.ae h1).and (Measure.quasiMeasurePreserving_snd.ae h2)
  intro c hc
  set p0 : ℝ := ‖pc c‖ with hp0
  have hp0pos : 0 < p0 := norm_pos_iff.2 (pc_ne_zero hc)
  set U : Set (Fin P.r → ℂ) := {c' | p0 / 2 < ‖pc c'‖ ∧ ‖pc c'‖ < 2 * p0} with hU
  have hUo : IsOpen U :=
    (isOpen_lt continuous_const (continuous_norm.comp pc_continuous)).inter
      (isOpen_lt (continuous_norm.comp pc_continuous) continuous_const)
  have hcU : c ∈ U := ⟨by linarith, by linarith⟩
  set e' : ℝ := ε / (2 * p0) ^ 2 with he'
  set R' : ℝ := R0 / (p0 / 2) with hR'
  have he'pos : 0 < e' := div_pos hε (by positivity)
  refine ⟨U, hUo, hcU, {g | g ∈ Glev P.k P.r (Fin.last P.r) ∧ e' ≤ GGl P.k P.r D.z D.z' g ∧
      ‖zetaL P.k P.r D.z D.z' (Fin.last P.r) g‖ ≤ R'},
    isCompact_zeta_le D.z D.z' D.z_mem D.z'_mem D.T_pos D.T'_pos e' R', fun g hg => lt_of_lt_of_le he'pos hg.2.1, ?_⟩
  intro c' hc' g hg hgK
  by_cases hd : (c', g) ∈ DomR P.k P.r D.z D.z'
  swap
  · exact radSp_zero_off Φ (x := (c', g)) hd
  rw [hΦ (c', g) hd]
  unfold resG
  have hc'O : c' ∈ OmX P.r := hd.1
  set x : Mx P.k P.r := wCell P.k P.r (Fin.last P.r) c' * g with hx
  obtain ⟨hDr, hDl⟩ := dmin_wCell D.z_mem D.z'_mem hc'O hg
  rw [← hx] at hDr hDl
  have hxG : x ∈ B.GV P.k P.r := hGV.mul_mem _ (Formalism.FourierDecayAlt.P.Qx3.wlist_glev hc'O _).1 _ hg.1

  have hF0 : ∀ y ∈ B.GV P.k P.r, Dmin P.k P.r D.z D.z' y ⟨P.r, by omega⟩ = pc c' →
      Dmin P.k P.r D.z D.z' y (Fin.last (P.r + 1)) = zetaL P.k P.r D.z D.z' (Fin.last P.r) g * pc c' → F y = 0 := by
    intro y hy hyr hyl
    by_contra hFy
    apply hgK
    have hsupp : y ∈ tsupport F := subset_tsupport F hFy
    have hb := hR0 y hsupp
    have hGy := hG y hy hFy
    rw [hyl] at hb
    have hGy' : Gf P.k P.r D.z D.z' y = Complex.normSq (pc c') * GGl P.k P.r D.z D.z' g := by
      unfold Formalism.QuantumDeterminants.Gf GGl
      rw [hyr, hyl, Complex.normSq_mul]
      ring
    have hpc1 : p0 / 2 < ‖pc c'‖ := hc'.1
    have hpc2 : ‖pc c'‖ < 2 * p0 := hc'.2
    have hpcpos : 0 < ‖pc c'‖ := by linarith
    have hns : Complex.normSq (pc c') = ‖pc c'‖ ^ 2 := by rw [Complex.sq_norm]
    refine ⟨hg, ?_, ?_⟩
    ·
      have hGG : ε ≤ ‖pc c'‖ ^ 2 * GGl P.k P.r D.z D.z' g := by rw [← hns, ← hGy']; exact hGy
      have hGGpos : 0 < GGl P.k P.r D.z D.z' g := hd.2.2
      have hsq : ‖pc c'‖ ^ 2 ≤ (2 * p0) ^ 2 := by nlinarith
      rw [he', div_le_iff₀ (by positivity)]
      nlinarith
    ·
      rw [norm_mul] at hb
      have hz0 : 0 ≤ ‖zetaL P.k P.r D.z D.z' (Fin.last P.r) g‖ := norm_nonneg _
      have hR0nn : 0 ≤ R0 := le_trans (by positivity) hb
      rw [hR', le_div_iff₀ (by positivity)]
      nlinarith
  have hJ0 : B.JF D F x = 0 := by
    unfold B.JF besselJ
    refine integral_eq_zero_of_ae (hae.mono fun p hp => ?_)
    obtain ⟨⟨ha, hn⟩, ⟨ha', hn'⟩⟩ := hp
    set a := Matrix.of p.1.1
    set n := Matrix.of p.1.2
    set a' := Matrix.of p.2.1
    set n' := Matrix.of p.2.2
    have hainv : a⁻¹ ∈ UWset P.k P.r D.z := (hW D.z).inv_mem _ ha
    have hninv : n⁻¹ ∈ Formalism.QuantumDeterminants.Nset P.k P.r := hN.inv_mem _ hn
    have hs1 : a⁻¹ * n⁻¹ ∈ Formalism.QuantumDeterminants.Sset P.k P.r D.z := ⟨a⁻¹, hainv, n⁻¹, hninv, rfl⟩
    have hs2 : n' ∈ Formalism.QuantumDeterminants.Sset P.k P.r D.z' := ⟨1, (hW D.z').one_mem, n', hn', (one_mul _).symm⟩
    have hs3 : (1 : Mx P.k P.r) ∈ Formalism.QuantumDeterminants.Sset P.k P.r D.z := ⟨1, (hW D.z).one_mem, 1, hN.one_mem, (mul_one _).symm⟩
    have hs4 : a' ∈ Formalism.QuantumDeterminants.Sset P.k P.r D.z' := ⟨a', ha', 1, hN.one_mem, (mul_one _).symm⟩
    have hinvD : ∀ l, Dmin P.k P.r D.z D.z' (a⁻¹ * n⁻¹ * x * n' * a') l = Dmin P.k P.r D.z D.z' x l := by
      intro l
      have e1 := diagonal_inverse_holds P.k P.r D.z D.z' D.z_mem D.z'_mem 1 hs3 a' hs4 (a⁻¹ * n⁻¹ * x * n') l
      rw [one_mul] at e1
      rw [e1]
      exact diagonal_inverse_holds P.k P.r D.z D.z' D.z_mem D.z'_mem _ hs1 n' hs2 x l
    have hyG : a⁻¹ * n⁻¹ * x * n' * a' ∈ B.GV P.k P.r :=
      hGV.mul_mem _ (hGV.mul_mem _ (hGV.mul_mem _ (hGV.mul_mem _ hainv.1 _ hninv.1) _ hxG) _ hn'.1) _ ha'.1
    have hFy : F (a⁻¹ * n⁻¹ * x * n' * a') = 0 :=
      hF0 _ hyG (by rw [hinvD]; exact hDr) (by rw [hinvD]; exact hDl)
    have hxy : (Matrix.of p.1.1)⁻¹ * (Matrix.of p.1.2)⁻¹ * x * Matrix.of p.2.2 * Matrix.of p.2.1 =
        a⁻¹ * n⁻¹ * x * n' * a' := rfl
    simp only [hxy, hFy, ContinuousLinearMap.comp_zero, ContinuousLinearMap.zero_comp, smul_zero, Pi.zero_apply]
  rw [hJ0, smul_zero]
end Formalism.FourierDecayAlt.P5.HerC
