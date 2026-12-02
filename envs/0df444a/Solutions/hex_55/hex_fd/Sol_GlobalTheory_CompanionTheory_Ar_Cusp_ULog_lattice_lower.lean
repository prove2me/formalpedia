-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Cusp.ULog.lattice_lower
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T18:28:29.077672+00:00
-- url     : https://prove2.me/submissions/feb4259c-b169-4737-b536-e5ccd57f1ef7

import Mathlib
import Definitions.hex_e5.hex_09.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsEigFrames
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_1f.hex_a6.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_IsPshLocallyIntegrableStatement
import Definitions.hex_50.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SiegelOfRiemann
import Definitions.hex_35.hex_04.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogPeriodsSubframeDetBounds
import Definitions.hex_ab.hex_65.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FirstMinimumAndCuspWeightBoundsStatement
import Definitions.hex_0f.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SymplecticPolydiscPeriodBasis
import Definitions.hex_d8.hex_17.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_Assembly
import Definitions.hex_bb.hex_8d.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_PRiemannExtensionSlices
import Definitions.hex_27.hex_fc.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_PPuncturedExpOrder
import Definitions.hex_d2.hex_fe.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_PLogCoverDescent
import Definitions.hex_b2.hex_24.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RiemannFormLowerBoundNearCusp
import Theorems.hex_a8.hex_f2.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_ULog_quad_re
import Theorems.hex_e5.hex_03.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_ULog_quad_vecMul
import Theorems.hex_49.hex_8f.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_ULog_real_lower
import Theorems.hex_0c.hex_52.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_ULog_final_num
import Theorems.hex_70.hex_57.Thm_GlobalTheory_CompanionTheory_Ar_CptOrigin_IsFibreWeight_congr
import Theorems.hex_81.hex_74.Thm_GlobalTheory_CompanionTheory_Ar_CxVal_one
import Theorems.hex_c1.hex_86.Thm_GlobalTheory_CompanionTheory_Ar_Flat_chartRadius_le_log_sum
import Theorems.hex_cb.hex_ee.Thm_GlobalTheory_CompanionTheory_Ar_Flat_exists_markedPeriods_frame
import Theorems.hex_0c.hex_63.Thm_GlobalTheory_CompanionTheory_Ar_Flat_siegel_of_riemann
import Theorems.hex_cb.hex_de.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_IsGrNorm_pos
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_52.hex_3f.Thm_GlobalTheory_IsSiegel_smul
import Theorems.hex_47.hex_52.Thm_GlobalTheory_lineDerivList_nil
import Theorems.hex_40.hex_19.Thm_GlobalTheory_lineDerivList_zero
import Theorems.hex_f0.hex_46.Thm_GlobalTheory_mem_siegelUpperCoords
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_11.hex_ec.Thm_GlobalTheory_riemannThetaJointForm_apply
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_e4.hex_a7.Thm_P2M_GroundTheory_Heights__Heights_AnalyticDerivBound_proof_c4dc9482a97a
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_3f.hex_e7.Thm_P2M_GroundTheory_Heights__Heights_ChartBounds_proof_40793fde9b4d
import Theorems.hex_aa.hex_a6.Thm_P2M_GroundTheory_Heights__Heights_GramEntryDeriv_proof_6d21669f8b15
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_6c.hex_4c.Thm_P2M_GroundTheory_Heights__Heights_InvEntryBound_proof_a14a7dfcd888
import Theorems.hex_06.hex_c2.Thm_P2M_GroundTheory_Heights__Heights_InvEntryDeriv_proof_53682d2e3ca1
import Theorems.hex_7d.hex_81.Thm_P2M_GroundTheory_Heights__Heights_LogDetGramDeriv_proof_744363b5faa9
import Theorems.hex_fc.hex_7d.Thm_P2M_GroundTheory_Heights__Heights_LowerBound_CuspWeightBound_proof_31f7e20228db
import Theorems.hex_36.hex_2e.Thm_P2M_GroundTheory_Heights__Heights_LowerBound_MinkowskiCovolumeBound_proof_2210cebcfdbc
import Theorems.hex_9e.hex_62.Thm_P2M_GroundTheory_Heights__Heights_MatrixDetDeriv_proof_956b2a556dd4
import Theorems.hex_24.hex_09.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_FullerData_hodgeAdd_apply_ea5c448a954c
import Theorems.hex_76.hex_49.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_ULogBound_proof_de64449d1f00
import Theorems.hex_6b.hex_06.Thm_P2M_GroundTheory_Heights__Heights_Regular_BoundedGlue_proof_d6b5ddec5d81
import Theorems.hex_5f.hex_65.Thm_P2M_GroundTheory_Heights__Heights_Regular_BoundedRegularisation_cond_316c4d34b69f
import Theorems.hex_c9.hex_c3.Thm_P2M_GroundTheory_Heights__Heights_Regular_BoundedRegularisation_proof_73a4e2c90db9
import Theorems.hex_45.hex_45.Thm_P2M_GroundTheory_Heights__Heights_Regular_ChartComparison_cond_bac5aea4635c
import Theorems.hex_ce.hex_d8.Thm_P2M_GroundTheory_Heights__Heights_Regular_ChartComparison_proof_cb37c5d74969
import Theorems.hex_90.hex_71.Thm_P2M_GroundTheory_Heights__Heights_Regular_CutoffsExist_proof_f4ff773d4377
import Theorems.hex_c1.hex_29.Thm_P2M_GroundTheory_Heights__Heights_Regular_ExpQuadMonomial_proof_22b86a7bc476
import Theorems.hex_f5.hex_0c.Thm_P2M_GroundTheory_Heights__Heights_Regular_GlueRegularised_proof_be8bfe7e35e8
import Theorems.hex_51.hex_2b.Thm_P2M_GroundTheory_Heights__Heights_Regular_HodgeDerivative_cond_486996f34029
import Theorems.hex_33.hex_cd.Thm_P2M_GroundTheory_Heights__Heights_Regular_HodgeDerivative_proof_27abaefb27c3
import Theorems.hex_22.hex_62.Thm_P2M_GroundTheory_Heights__Heights_Regular_ImTauBounds_cond_ec84fd83f2cc
import Theorems.hex_f7.hex_9a.Thm_P2M_GroundTheory_Heights__Heights_Regular_ImTauBounds_proof_397d8edaeedc
import Theorems.hex_6a.hex_da.Thm_P2M_GroundTheory_Heights__Heights_Regular_KernelPositive_proof_687b7bbd009c
import Theorems.hex_3d.hex_8c.Thm_P2M_GroundTheory_Heights__Heights_Regular_LogCoverDescent_proof_127abfd0e166
import Theorems.hex_5b.hex_3d.Thm_P2M_GroundTheory_Heights__Heights_Regular_LogLogRegularisation_cond_f9f2c3ab48b3
import Theorems.hex_e7.hex_98.Thm_P2M_GroundTheory_Heights__Heights_Regular_LogLogRegularisation_proof_3bd5ae614b76
import Theorems.hex_ae.hex_08.Thm_P2M_GroundTheory_Heights__Heights_Regular_MollifiedLowerBound_proof_5068d8d26e40
import Theorems.hex_66.hex_b3.Thm_P2M_GroundTheory_Heights__Heights_Regular_PolyMaxOscillation_proof_a78a3cff7a91
import Theorems.hex_e3.hex_35.Thm_P2M_GroundTheory_Heights__Heights_Regular_PuncturedExpOrder_proof_da882b5a154f
import Theorems.hex_e6.hex_73.Thm_P2M_GroundTheory_Heights__Heights_Regular_RiemannExtensionSlices_proof_5560ddb795d4
import Theorems.hex_12.hex_11.Thm_P2M_GroundTheory_Heights__Heights_Regular_Tau0Holomorphic_cond_95b17f3446db
import Theorems.hex_19.hex_a8.Thm_P2M_GroundTheory_Heights__Heights_Regular_Tau0Holomorphic_proof_f5a6b6c21e9e
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.lineDerivList_nil
attribute [local simp] GlobalTheory.lineDerivList_zero
attribute [local simp] GlobalTheory.mem_siegelUpperCoords
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
attribute [local simp] GlobalTheory.riemannThetaJointForm_apply
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] P2M_GroundTheory_Heights__Heights_NineStatements_FullerData_hodgeAdd_apply_ea5c448a954c
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
open NumberField Matrix Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GroundTheory.Heights₂.Heights.LowerBoundFree GroundTheory.Heights₂.Heights.Regular
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.ULog
namespace GlobalTheory.CompanionTheory.Ar.Cusp.ULog
theorem _root_.solution {n a g : ℕ} {Λ : Type} [AddCommGroup Λ] (L : Flat.LogPeriods n a g Λ) :
    ∃ ρ K : ℝ, 0 < ρ ∧ 1 ≤ K ∧ ∀ w ∈ logCover L.a_le, ‖expCover a w‖ < ρ → ∀ v : Λ, v ≠ 0 →
      1 ≤ K * Flat.logSize a (expCover a w) *
        (L.P w v ⬝ᵥ L.H (expCover a w) *ᵥ star (L.P w v)).re := by
  obtain ⟨bas, Q, A, T0, hsym, hAd, hdet, -, -, hAP, hQP⟩ :=
    Flat.exists_markedPeriods_frame n a g Λ L
  obtain ⟨ρ₁, c, C, hρ₁, hρ₁1, hc, hb⟩ :=
    (ImTauBounds.cond RiemannExtensionSlices.proof PuncturedExpOrder.proof LogCoverDescent.proof)
      n a g Q
  have hC' : 0 < |C| + 1 := by positivity
  have he : 0 < Real.exp 1 + 2 := by positivity
  refine ⟨ρ₁, c⁻¹ + (|C| + 1) * (Real.exp 1 + 2) + 1, hρ₁, ?_, ?_⟩
  · have : 0 < c⁻¹ := inv_pos.2 hc
    have : 0 < (|C| + 1) * (Real.exp 1 + 2) := by positivity
    linarith
  intro w hw hzρ v hv
  obtain ⟨z, hzdef⟩ : ∃ z, z = expCover a w := ⟨_, rfl⟩
  rw [← hzdef] at hzρ ⊢
  have hz1 : ∀ k, ‖z k‖ < 1 := fun k =>
    lt_of_le_of_lt (norm_le_pi_norm z k) (hzρ.trans hρ₁1)
  have h0 : ∀ i : Fin n, i.val < a → z i ≠ 0 := by
    intro i hi
    rw [hzdef]
    simp [expCover, hi, Complex.exp_ne_zero]
  have hzc : expCover a w ∈ Metric.closedBall (0 : Fin n → ℂ) ρ₁ := by
    rw [← hzdef]
    simpa [dist_zero_right] using hzρ.le
  obtain ⟨hb1, hb2⟩ := hb w hw hzc
  rw [← hzdef] at hb2
  obtain ⟨hr1, hr2⟩ := Flat.chartRadius_le_log_sum L.a_le z hz1 h0
  obtain ⟨r, hr⟩ : ∃ r, r = GroundTheory.Heights₂.Heights.chartRadius L.a_le z := ⟨_, rfl⟩
  rw [← hr] at hr1 hr2 hb2
  obtain ⟨Y, hYdef⟩ : ∃ Y, Y = (Q.τ w).map Complex.im := ⟨_, rfl⟩
  obtain ⟨X, hXdef⟩ : ∃ X, X = (Q.τ w).map Complex.re := ⟨_, rfl⟩
  rw [← hYdef] at hb1 hb2
  have hYp : Y.PosDef := hYdef ▸ Q.im_posDef w hw
  have ht : 0 < (|C| + 1) * r := mul_pos hC' (by linarith)
  have hle : (((|C| + 1) * r) • (1 : Matrix (Fin g) (Fin g) ℝ) - Y).PosSemidef := by
    have h1 : ((((|C| + 1) - C) * r) • (1 : Matrix (Fin g) (Fin g) ℝ)).PosSemidef := by
      refine Matrix.PosSemidef.one.smul ?_
      have : 0 ≤ (|C| + 1) - C := by linarith [le_abs_self C]
      exact mul_nonneg this (by linarith)
    have h2 := hb2.add h1
    have e : (C * r) • (1 : Matrix (Fin g) (Fin g) ℝ) - Y +
        ((|C| + 1 - C) * r) • (1 : Matrix (Fin g) (Fin g) ℝ) =
        ((|C| + 1) * r) • (1 : Matrix (Fin g) (Fin g) ℝ) - Y := by
      module
    rwa [e] at h2

  let Am : Matrix (Fin g) (Fin g) ℂ := Matrix.of fun i => L.P w (bas (.inl i))
  let Bm : Matrix (Fin g) (Fin g) ℂ := Matrix.of fun i => L.P w (bas (.inr i))
  obtain ⟨h1, -, -, h4⟩ := Flat.siegel_of_riemann g Am Bm (L.H (expCover a w)) (L.herm w hw)
    (L.pos w hw) (fun i j => ⟨(L.im w hw (bas (.inl i)) (bas (.inl j))).trans (by simp [(hsym i j).1]),
      (L.im w hw (bas (.inr i)) (bas (.inr j))).trans (by simp [(hsym i j).2.1]),
      (L.im w hw (bas (.inl i)) (bas (.inr j))).trans (by
        rw [(hsym i j).2.2]; split_ifs <;> simp)⟩)
  have hB : Bm = Q.τ w * Am := by
    ext j k
    have h := congrFun (hQP w hw j) k
    rw [Finset.sum_apply] at h
    simpa [Am, Bm, Matrix.mul_apply] using h
  have hτ : Bm * Am⁻¹ = Q.τ w := by
    rw [hB, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 h1), Matrix.mul_one]
  rw [hτ, ← hYdef] at h4

  obtain ⟨av, hav⟩ : ∃ av : Fin g → ℤ, av = fun i => bas.repr v (.inl i) := ⟨_, rfl⟩
  obtain ⟨nv, hnv⟩ : ∃ nv : Fin g → ℤ, nv = fun i => bas.repr v (.inr i) := ⟨_, rfl⟩
  have hne : av ≠ 0 ∨ nv ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    apply hv
    have : bas.repr v = 0 := by
      ext x
      rcases x with i | i
      · exact congrFun (hav.symm.trans hcon.1) i
      · exact congrFun (hnv.symm.trans hcon.2) i
    simpa using this
  have hvs : v = ∑ i, av i • bas (.inl i) + ∑ j, nv j • bas (.inr j) := by
    have := (bas.sum_repr v).symm
    rw [Fintype.sum_sum_type] at this
    rw [hav, hnv]
    exact this
  obtain ⟨x, hx⟩ : ∃ x : Fin g → ℂ, x = fun k => ((av k : ℝ) + ((fun j => (nv j : ℝ)) ᵥ* X) k : ℝ) +
      (((fun j => (nv j : ℝ)) ᵥ* Y) k : ℝ) * Complex.I := ⟨_, rfl⟩
  have hPv : L.P w v = x ᵥ* Am := by
    have hx' : ∀ k, x k = (av k : ℂ) + ∑ j, (nv j : ℂ) * Q.τ w j k := by
      intro k
      rw [hx]
      apply Complex.ext
      · simp [vecMul, dotProduct, hXdef, hYdef, Complex.re_sum]
      · simp [vecMul, dotProduct, hXdef, hYdef, Complex.im_sum]
    have hf : ∀ j, L.P w (bas (.inr j)) = Q.τ w j ᵥ* Am := by
      intro j
      rw [hQP w hw j]
      ext k
      simp [vecMul, dotProduct, Am, Finset.sum_apply]
    rw [hvs]
    simp only [map_add, map_sum, map_zsmul, hf]
    ext k
    have e1 : (∑ i, av i • L.P w (bas (.inl i))) k = ∑ i, (av i : ℂ) * Am i k := by
      simp [Finset.sum_apply, Am]
    have e2 : (∑ j, nv j • (Q.τ w j ᵥ* Am)) k = ∑ j, (nv j : ℂ) * ∑ i, Q.τ w j i * Am i k := by
      simp [Finset.sum_apply, vecMul, dotProduct]
    rw [Pi.add_apply, e1, e2]
    simp only [vecMul, dotProduct, hx', add_mul, Finset.sum_add_distrib, Finset.sum_mul,
      Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    ring
  have hV := real_lower hYp ht (hYdef ▸ hb1) hc hle X av nv hne
  have hq := quad_re (Y⁻¹) ((fun k => (av k : ℝ)) + (fun j => (nv j : ℝ)) ᵥ* X)
    ((fun j => (nv j : ℝ)) ᵥ* Y)
  have hval : (L.P w v ⬝ᵥ L.H z *ᵥ star (L.P w v)).re =
      (((fun k => (av k : ℝ)) + (fun k => (nv k : ℝ)) ᵥ* X) ⬝ᵥ Y⁻¹ *ᵥ
        ((fun k => (av k : ℝ)) + (fun k => (nv k : ℝ)) ᵥ* X)) +
      ((fun k => (nv k : ℝ)) ᵥ* Y) ⬝ᵥ Y⁻¹ *ᵥ ((fun k => (nv k : ℝ)) ᵥ* Y) := by
    rw [hPv, quad_vecMul, hzdef, h4, hx]
    exact hq
  rw [hval]
  have hS : 1 ≤ Flat.logSize a z := by
    have : 0 ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < a), |Real.log ‖z i‖| :=
      Finset.sum_nonneg fun _ _ => abs_nonneg _
    simp only [Flat.logSize]
    linarith
  refine final_num hc ht hS ?_ ?_ hV
  · have : 0 < (|C| + 1) * (Real.exp 1 + 2) := by positivity
    linarith
  · have hr3 : r ≤ (Real.exp 1 + 2) * Flat.logSize a z := hr2
    have h5 : 0 < c⁻¹ := inv_pos.2 hc
    have h6 : (|C| + 1) * r ≤ (|C| + 1) * ((Real.exp 1 + 2) * Flat.logSize a z) :=
      mul_le_mul_of_nonneg_left hr3 hC'.le
    have h7 : (c⁻¹ + 1) * Flat.logSize a z ≥ 0 := by
      have : (0 : ℝ) ≤ Flat.logSize a z := by linarith
      positivity
    nlinarith
end GlobalTheory.CompanionTheory.Ar.Cusp.ULog
