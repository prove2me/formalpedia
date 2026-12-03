-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Cusp.uLogBound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T18:32:35.911946+00:00
-- url     : https://prove2.me/submissions/bccf3513-574a-49fd-9be4-9f63b99458f7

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
import Theorems.hex_55.hex_fd.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_ULog_lattice_lower
import Theorems.hex_88.hex_50.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_ULog_first_minimum_sq_lower_bound
import Theorems.hex_49.hex_4b.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_ULog_two_log_le
import Theorems.hex_fa.hex_9a.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_ULog_det_term
import Theorems.hex_44.hex_9e.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_ULog_gram_eq
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_b2.hex_e3.Thm_GlobalTheory_T_first_minimum_and_cusp_weight_bounds
import Theorems.hex_47.hex_52.Thm_GlobalTheory_lineDerivList_nil
import Theorems.hex_40.hex_19.Thm_GlobalTheory_lineDerivList_zero
import Theorems.hex_f0.hex_46.Thm_GlobalTheory_mem_siegelUpperCoords
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_11.hex_ec.Thm_GlobalTheory_riemannThetaJointForm_apply
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_24.hex_09.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_FullerData_hodgeAdd_apply_ea5c448a954c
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
open ULog
namespace GlobalTheory.CompanionTheory.Ar.Cusp
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n a g : ℕ) (Λ : Type) [AddCommGroup Λ] [Module (𝓞 E) Λ] (Ψ : Type) [Fintype Ψ] (L : ActPeriods E n a g Λ) (σ : Ψ → (𝓞 E →+* ℂ)) (m : ℕ) (b : Ψ → Fin m → (Fin n → ℂ) → Fin g → ℂ), IsCMFam σ → 1 ≤ m → IsEigFrames (Metric.ball 0 1) L.B σ b → ∃ ρ C : ℝ, 0 < ρ ∧ ∀ w (hw : w ∈ logCover L.a_le), ‖expCover a w‖ < ρ → 1 ≤ C * Flat.logSize a (expCover a w) * (L.riem w hw).lam1 ^ 2 ∧ (L.riem w hw).cuspW σ ≤ C * (1 + Real.log (Flat.logSize a (expCover a w))) ∧ |(L.riem w hw).logDet (fun τ i => b τ i (expCover a w))| ≤ C * (1 + Real.log (Flat.logSize a (expCover a w))) := by
  intro E _ _ _ n a g Λ _ _ Ψ _ L σ m b hσ hm hb
  have h0ball : (0 : Fin n → ℂ) ∈ Metric.ball (0 : Fin n → ℂ) 1 := Metric.mem_ball_self one_pos
  have hΨ : Nonempty Ψ := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    obtain ⟨s⟩ : Nonempty (E →+* ℂ) := inferInstance
    have := hσ.2 (s.comp (algebraMap (𝓞 E) E))
    simp only [IsEmpty.exists_iff, not_false_eq_true, iff_true] at this
  obtain ⟨τ₀⟩ := hΨ
  have hg : 0 < g := by
    rcases Nat.eq_zero_or_pos g with h | h
    · subst h
      exact absurd (Subsingleton.elim _ _) ((hb.2 0 h0ball τ₀).1.ne_zero ⟨0, hm⟩)
    · exact h
  haveI : Nontrivial Λ := by
    have hrk := L.rank
    exact Module.nontrivial_of_finrank_pos (R := ℤ) (by omega)
  obtain ⟨ρ₁, K, hρ₁, hK, hl⟩ := lattice_lower L.toLogPeriods
  have hdet : ∀ τ, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ z in 𝓝 (0 : Fin n → ℂ),
      (∀ i : Fin n, i.val < a → z i ≠ 0) → (L.H z).IsHermitian →
      |Real.log ((Matrix.of fun i => b τ i z) * L.H z * (Matrix.of fun i => b τ i z)ᴴ).det.re| ≤
        C * (1 + Real.log (Flat.logSize a z)) := by
    intro τ
    refine det_term L.toLogPeriods (fun z => Matrix.of fun i => b τ i z) ?_ ?_
    · refine continuousAt_pi.2 fun i => ?_
      exact ((hb.1 τ i).continuousOn).continuousAt (Metric.isOpen_ball.mem_nhds h0ball)
    · have := LinearIndependent.rank_matrix (M := Matrix.of fun i => b τ i 0) (hb.2 0 h0ball τ).1
      rwa [Fintype.card_fin] at this
  choose Cτ hCτ0 hCτ using hdet
  obtain ⟨ρ₂, hρ₂, hball⟩ := Metric.eventually_nhds_iff_ball.1 (eventually_all.2 hCτ)
  obtain ⟨D, hDdef⟩ : ∃ D : ℝ, D = Real.log (2 * Fintype.card Ψ * m * (|(discr E : ℝ)| ^ (1 / (Module.finrank ℚ E : ℝ)))) := ⟨_, rfl⟩
  obtain ⟨Nn, hNn⟩ : ∃ Nn : ℝ, Nn = Fintype.card Ψ * m := ⟨_, rfl⟩
  have hNn0 : 0 ≤ Nn := by rw [hNn]; positivity
  have hlogK : 0 ≤ Real.log K := Real.log_nonneg hK
  have hC2 : 0 ≤ Nn * (Real.log K + |D| + 1) := by positivity
  have hC3 : 0 ≤ ∑ τ, Cτ τ := Finset.sum_nonneg fun τ _ => hCτ0 τ
  refine ⟨min (min ρ₁ ρ₂) 1, K + Nn * (Real.log K + |D| + 1) + ∑ τ, Cτ τ,
    lt_min (lt_min hρ₁ hρ₂) one_pos, fun w hw hz => ?_⟩
  obtain ⟨z, hzdef⟩ : ∃ z, z = expCover a w := ⟨_, rfl⟩
  rw [← hzdef] at hz
  have hzρ₁ : ‖z‖ < ρ₁ := lt_of_lt_of_le hz ((min_le_left _ _).trans (min_le_left _ _))
  have hzρ₂ : z ∈ Metric.ball (0 : Fin n → ℂ) ρ₂ := by
    have : ‖z‖ < ρ₂ := lt_of_lt_of_le hz ((min_le_left _ _).trans (min_le_right _ _))
    simpa [dist_zero_right] using this
  have hz1 : z ∈ Metric.ball (0 : Fin n → ℂ) 1 := by
    have : ‖z‖ < 1 := lt_of_lt_of_le hz (min_le_right _ _)
    simpa [dist_zero_right] using this
  have h0 : ∀ i : Fin n, i.val < a → z i ≠ 0 := by
    intro i hi
    rw [hzdef]
    simp [expCover, hi, Complex.exp_ne_zero]
  have hS : 1 ≤ Flat.logSize a z := by
    have : 0 ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < a), |Real.log ‖z i‖| :=
      Finset.sum_nonneg fun _ _ => abs_nonneg _
    simp only [Flat.logSize]
    linarith
  have hT : 0 < K * Flat.logSize a z := by
    have : 0 < K := by linarith
    have : 0 < Flat.logSize a z := by linarith
    positivity
  have hlogS : 0 ≤ Real.log (Flat.logSize a z) := Real.log_nonneg hS
  obtain ⟨hl0, hl1⟩ := first_minimum_sq_lower_bound (L.riem w hw) hT (fun v hv => by
    have := hl w hw (by rw [← hzdef]; exact hzρ₁) v hv
    rw [← hzdef] at this
    have e : (L.riem w hw).normSq v = (L.P w v ⬝ᵥ L.H z *ᵥ star (L.P w v)).re := by
      rw [hzdef]
      rfl
    rw [e]
    exact this)
  have hrank : (L.riem w hw).HasRank σ m := by
    intro τ
    obtain ⟨hli, hsp⟩ := hb.2 z hz1 τ
    have e : (L.riem w hw).B = L.B z := by rw [hzdef]; rfl
    rw [e, ← hsp, finrank_span_eq_card hli, Fintype.card_fin]
  obtain ⟨-, -, -, -, hU⟩ := GlobalTheory.T.first_minimum_and_cusp_weight_bounds E g Λ Ψ (L.riem w hw) σ m hσ hrank hm
  rw [← hzdef]
  have hone : (1 : ℝ) ≤ 1 + Real.log (Flat.logSize a z) := by linarith
  refine ⟨?_, ?_, ?_⟩
  · have hl2 : 0 ≤ Flat.logSize a z * (L.riem w hw).lam1 ^ 2 := by
      have : 0 ≤ Flat.logSize a z := by linarith
      positivity
    have h5 : 0 ≤ (Nn * (Real.log K + |D| + 1) + ∑ τ, Cτ τ) *
        (Flat.logSize a z * (L.riem w hw).lam1 ^ 2) := mul_nonneg (add_nonneg hC2 hC3) hl2
    nlinarith
  · have h2 := two_log_le hK hS hl0 hl1
    have h3 : (L.riem w hw).cuspW σ ≤ Nn * (Real.log K + Real.log (Flat.logSize a z) + D) := by
      rw [hNn, hDdef]
      refine hU.trans ?_
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      linarith
    have h4 : Nn * (Real.log K + Real.log (Flat.logSize a z) + D) ≤
        Nn * (Real.log K + |D| + 1) * (1 + Real.log (Flat.logSize a z)) := by
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hNn0
      have := le_abs_self D
      have := abs_nonneg D
      nlinarith
    have h5 : 0 ≤ (K + ∑ τ, Cτ τ) * (1 + Real.log (Flat.logSize a z)) := by
      have : 0 ≤ K := by linarith
      positivity
    nlinarith
  · have hterm : ∀ τ, |Real.log ((L.riem w hw).gram fun i => b τ i z).det.re| ≤
        Cτ τ * (1 + Real.log (Flat.logSize a z)) := by
      intro τ
      have hH : (L.H z).IsHermitian := by
        rw [hzdef]
        exact L.herm w hw
      have e : (L.riem w hw).Hm = L.H z := by rw [hzdef]; rfl
      rw [gram_eq, Matrix.det_transpose, e]
      exact hball z hzρ₂ τ h0 hH
    have h6 : |(L.riem w hw).logDet (fun τ i => b τ i z)| ≤
        ∑ τ, Cτ τ * (1 + Real.log (Flat.logSize a z)) := by
      simp only [RiemLat.logDet]
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun τ _ => hterm τ)
    rw [← Finset.sum_mul] at h6
    have h7 : 0 ≤ (K + Nn * (Real.log K + |D| + 1)) * (1 + Real.log (Flat.logSize a z)) := by
      have : 0 ≤ K := by linarith
      positivity
    nlinarith
end GlobalTheory.CompanionTheory.Ar.Cusp
