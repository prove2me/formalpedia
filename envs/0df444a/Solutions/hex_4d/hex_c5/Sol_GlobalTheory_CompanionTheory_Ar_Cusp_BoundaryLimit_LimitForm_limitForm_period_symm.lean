-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Cusp.BoundaryLimit.LimitForm.limitForm_period_symm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T10:24:48.061732+00:00
-- url     : https://prove2.me/submissions/1ed041ec-5df7-4544-8599-a810082133fc

import Mathlib
import Definitions.hex_e5.hex_09.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsEigFrames
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_1f.hex_a6.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_IsPshLocallyIntegrableStatement
import Definitions.hex_56.hex_bb.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LogPeriodLimit
import Definitions.hex_e9.hex_88.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsIsChart
import Definitions.hex_4a.hex_20.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsotropicSublatticeCovolumePositiveStatement
import Definitions.hex_7b.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RiemannLatticeEigenProjectionStatement
import Definitions.hex_be.hex_91.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsIntPreimageOfOrthogonalKernelStatement
import Definitions.hex_a5.hex_81.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RiemannFormHermitianLatticeStatement
import Definitions.hex_ca.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ChartQHermitianAndRealPairing
import Theorems.hex_1d.hex_87.Thm_GlobalTheory_CompanionTheory_ToricBasis_symm_of_posSemidef
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_47.hex_52.Thm_GlobalTheory_lineDerivList_nil
import Theorems.hex_40.hex_19.Thm_GlobalTheory_lineDerivList_zero
import Theorems.hex_f0.hex_46.Thm_GlobalTheory_mem_siegelUpperCoords
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_11.hex_ec.Thm_GlobalTheory_riemannThetaJointForm_apply
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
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



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.BoundaryLimit GlobalTheory.CompanionTheory.Ar.Cusp.BoundaryLimit.LimitForm
open NumberField Matrix Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GroundTheory.Heights₂.Heights.LowerBoundFree GroundTheory.Heights₂.Heights.Regular
open GlobalTheory.CompanionTheory.Ar.RiemannLimit GlobalTheory.CompanionTheory.Ar.Cusp.BoundaryLimit
variable {n a g : ℕ} {Λ : Type} [AddCommGroup Λ]
namespace GlobalTheory.CompanionTheory.Ar.Cusp.BoundaryLimit.LimitForm
theorem _root_.solution {L : Flat.LogPeriods n a g Λ} {bas : Module.Basis (Fin g ⊕ Fin g) ℤ Λ}
    {A T0 : (Fin n → ℂ) → Matrix (Fin g) (Fin g) ℂ} {B : Fin a → Matrix (Fin g) (Fin g) ℤ} {c ρ : ℝ}
    (h : IsChart L bas A T0 B c ρ) : (T0 0)ᵀ = T0 0 := by
  have hBT : ∀ j, (B j)ᵀ = B j := fun j => GlobalTheory.CompanionTheory.ToricBasis.symm_of_posSemidef (h.B_psd j)
  let ws : ℕ → Fin n → ℂ := fun m k => if k.val < a then -((m : ℂ) + 1) else 0
  have hmem : ∀ m, ws m ∈ logCover L.a_le := by
    intro m
    refine ⟨fun i => ?_, fun k hk => ?_⟩
    · have hi : (Fin.castLE L.a_le i).val < a := i.2
      simp only [ws, hi, if_true]
      have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      simp
      linarith
    · simp [ws, not_lt.2 hk]
  have hexp : Tendsto (fun m : ℕ => Complex.exp (-((m : ℂ) + 1))) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have e : ∀ m : ℕ, ‖Complex.exp (-((m : ℂ) + 1))‖ = Real.exp (-((m : ℝ) + 1)) := by
      intro m
      rw [Complex.norm_exp]
      simp
    simp only [e]
    exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop))
  have hz : Tendsto (fun m => expCover a (ws m)) atTop (𝓝 (0 : Fin n → ℂ)) := by
    rw [tendsto_pi_nhds]
    intro k
    by_cases hk : k.val < a
    · simpa [expCover, ws, hk] using hexp
    · simp [expCover, ws, hk]
  have h0 : (0 : Fin n → ℂ) ∈ Metric.ball (0 : Fin n → ℂ) 1 := Metric.mem_ball_self one_pos
  have hlim : Tendsto (fun m => T0 (expCover a (ws m))) atTop (𝓝 (T0 0)) :=
    ((h.T_cont.continuousAt (Metric.isOpen_ball.mem_nhds h0)).tendsto).comp hz
  have each : ∀ m, (T0 (expCover a (ws m)))ᵀ = T0 (expCover a (ws m)) := by
    intro m
    have h1 := h.sym _ (hmem m)
    simp only [tauAt] at h1
    have h3 : (∑ j, (ws m (Fin.castLE L.a_le j) / (2 * Real.pi * Complex.I)) •
        (B j).map (fun x : ℤ => (x : ℂ)))ᵀ =
        ∑ j, (ws m (Fin.castLE L.a_le j) / (2 * Real.pi * Complex.I)) •
          (B j).map (fun x : ℤ => (x : ℂ)) := by
      rw [Matrix.transpose_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.transpose_smul, ← Matrix.transpose_map, hBT]
    rw [Matrix.transpose_add, h3] at h1
    exact add_right_cancel h1
  have hc1 : Continuous (fun N : Matrix (Fin g) (Fin g) ℂ => Nᵀ) := continuous_id.matrix_transpose
  exact tendsto_nhds_unique ((hc1.tendsto _).comp hlim) (hlim.congr fun m => (each m).symm)
end GlobalTheory.CompanionTheory.Ar.Cusp.BoundaryLimit.LimitForm
