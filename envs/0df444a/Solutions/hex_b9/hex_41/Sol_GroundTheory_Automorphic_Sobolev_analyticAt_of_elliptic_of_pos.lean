-- Prove2me | solution 1 for GroundTheory.Automorphic.Sobolev.analyticAt_of_elliptic_of_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T16:07:55.112663+00:00
-- url     : https://prove2.me/submissions/61e6ce56-6daa-47a5-9a7e-a9d04647205f

import Mathlib
import Definitions.hex_1e.hex_cb.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoSeries
import Definitions.hex_42.hex_24.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoStep
import Definitions.hex_ca.hex_87.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoGarding
import Definitions.hex_97.hex_39.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoelliptic
import Theorems.hex_5c.hex_d5.Thm_GroundTheory_Automorphic_Sobolev_exists_norm_iteratedFDeriv_le_of_wN
import Theorems.hex_a0.hex_65.Thm_GroundTheory_Automorphic_Sobolev_exists_coef_bound
import Theorems.hex_af.hex_04.Thm_GroundTheory_Automorphic_IsHilbertSchmidt_comp_left
import Theorems.hex_55.hex_b0.Thm_GroundTheory_Automorphic_Sobolev_HasOrder_comp
import Theorems.hex_d9.hex_65.Thm_GroundTheory_Automorphic_Sobolev_HasOrder_mono
import Theorems.hex_9a.hex_48.Thm_GroundTheory_Automorphic_Sobolev_IsLocal_comp
import Theorems.hex_a5.hex_9a.Thm_GroundTheory_Automorphic_Sobolev_OpBound_comp
import Theorems.hex_85.hex_ad.Thm_GroundTheory_Automorphic_Sobolev_OpBound_mono
import Theorems.hex_34.hex_1f.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_convolutionCLM
import Theorems.hex_ae.hex_a7.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_lineDerivCLM
import Theorems.hex_ea.hex_2b.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_sub
import Theorems.hex_12.hex_5a.Thm_GroundTheory_Automorphic_Sobolev_analyticAt_of_norm_iteratedFDeriv_le
import Theorems.hex_d6.hex_8b.Thm_GroundTheory_Automorphic_Sobolev_dT_congr_of_eventuallyEq
import Theorems.hex_a4.hex_1b.Thm_GroundTheory_Automorphic_Sobolev_dualEquiv_apply
import Theorems.hex_58.hex_84.Thm_GroundTheory_Automorphic_Sobolev_elliptic_estimate
import Theorems.hex_db.hex_af.Thm_GroundTheory_Automorphic_Sobolev_exists_cutoff
import Theorems.hex_81.hex_38.Thm_GroundTheory_Automorphic_Sobolev_exists_norm_iteratedFDeriv_pow_le
import Theorems.hex_76.hex_ac.Thm_GroundTheory_Automorphic_Sobolev_hsD_congr_of_eventuallyEq
import Theorems.hex_91.hex_27.Thm_GroundTheory_Automorphic_Sobolev_hsD_le_norm_iteratedFDeriv
import Theorems.hex_f9.hex_2b.Thm_GroundTheory_Automorphic_Sobolev_pderiv_eq_dT
import Theorems.hex_60.hex_ee.Thm_GroundTheory_Automorphic_Sobolev_sobolev_pointwise
import Theorems.hex_e5.hex_1b.Thm_GroundTheory_Automorphic_Sobolev_weighted_derivative_bound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.Sobolev.SobolevSpace.toDistribution_convolutionCLM
attribute [local simp] GroundTheory.Automorphic.Sobolev.SobolevSpace.toDistribution_lineDerivCLM
attribute [local simp] GroundTheory.Automorphic.Sobolev.SobolevSpace.toDistribution_sub
attribute [local simp] GroundTheory.Automorphic.Sobolev.dualEquiv_apply



set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.Sobolev
open MeasureTheory Finset
open scoped ContDiff
noncomputable section
variable {n : ℕ}
namespace GroundTheory.Automorphic.Sobolev
theorem _root_.solution (hn : 0 < n) {m : ℕ} (hm : 1 ≤ m)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {A : Finset (Fin n → ℕ)} {a : (Fin n → ℕ) → EuclideanSpace ℝ (Fin n) → ℂ}
    (hA : ∀ α ∈ A, mabs α ≤ m) (ha : ∀ α ∈ A, AnalyticOn ℝ (a α) Ω)
    (hell : ∀ x ∈ Ω, ∀ ξ : EuclideanSpace ℝ (Fin n), ξ ≠ 0 → prinSymbol A a m x ξ ≠ 0)
    {u : EuclideanSpace ℝ (Fin n) → ℂ} (hu : ContDiffOn ℝ ∞ u Ω)
    (hDu : ∀ x ∈ Ω, diffOp A a u x = 0) {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ Ω) :
    AnalyticAt ℝ u x₀ := by
  classical
  have haAt : ∀ α ∈ A, AnalyticAt ℝ (a α) x₀ := fun α hα ↦
    (hΩ.analyticOn_iff_analyticOnNhd.1 (ha α hα)) x₀ hx₀
  obtain ⟨ρ, hρ, Ca0, Ma0, hCa0, hMa0, hcb⟩ := exists_coef_bound haAt
  obtain ⟨ε, hε, hεΩ⟩ := Metric.isOpen_iff.1 hΩ x₀ hx₀
  set R₁ := min ε ρ with hR₁
  have hR₁0 : 0 < R₁ := lt_min hε hρ

  obtain ⟨θ, hθ, hθc, _, hθs, hθ1⟩ := exists_cutoff x₀ hR₁0
  have hθC : ContDiff ℝ ∞ (fun y ↦ ((θ y : ℂ))) := Complex.ofRealCLM.contDiff.comp hθ
  have hθc' : HasCompactSupport (fun y ↦ ((θ y : ℂ))) :=
    hθc.comp_left (g := fun t : ℝ ↦ (t : ℂ)) Complex.ofReal_zero
  have hθΩ : tsupport (fun y ↦ ((θ y : ℂ))) ⊆ Ω :=
    (tsupport_comp_subset (g := fun t : ℝ ↦ (t : ℂ)) Complex.ofReal_zero θ).trans
      (hθs.trans ((Metric.ball_subset_ball (min_le_left _ _)).trans hεΩ))
  have haC : ∀ α ∈ A, ContDiffOn ℝ ∞ (a α) Ω := fun α hα ↦
    (ha α hα).contDiffOn hΩ.uniqueDiffOn
  set ã : (Fin n → ℕ) → EuclideanSpace ℝ (Fin n) → ℂ := fun α y ↦ ((θ y : ℂ)) * a α y with hã
  set ũ : EuclideanSpace ℝ (Fin n) → ℂ := fun y ↦ ((θ y : ℂ)) * u y with hũ
  have hãC : ∀ α ∈ A, ContDiff ℝ ∞ (ã α) := fun α hα ↦
    contDiff_mul_of_tsupport hΩ (haC α hα) hθC hθΩ
  have hũC : ContDiff ℝ ∞ ũ := contDiff_mul_of_tsupport hΩ hu hθC hθΩ
  have hũc : HasCompactSupport ũ := hθc'.mul_right

  have hbnd : ∀ α ∈ A, ∃ C, ∀ x, ‖ã α x‖ ≤ C := fun α hα ↦
    (hãC α hα).continuous.bounded_above_of_compact_support hθc'.mul_right
  choose! Cb hCb using hbnd
  set A₀ : ℝ := ∑ α ∈ A, |Cb α| with hA₀def
  have hA₀0 : 0 ≤ A₀ := Finset.sum_nonneg fun α _ ↦ abs_nonneg _
  have hA₀ : ∀ α ∈ A, ∀ x, ‖ã α x‖ ≤ A₀ := fun α hα x ↦
    (hCb α hα x).trans ((le_abs_self _).trans
      (Finset.single_le_sum (f := fun β ↦ |Cb β|) (fun β _ ↦ abs_nonneg _) hα))

  set R₂ := R₁ / 2 with hR₂
  have hR₂0 : 0 < R₂ := by positivity
  have hev : ∀ y ∈ Metric.ball x₀ R₂, (∀ α, ã α =ᶠ[nhds y] a α) ∧ ũ =ᶠ[nhds y] u := by
    intro y hy
    have hnb : Metric.ball x₀ R₂ ∈ nhds y := Metric.isOpen_ball.mem_nhds hy
    refine ⟨fun α ↦ ?_, ?_⟩
    · filter_upwards [hnb] with z hz
      simp [hã, hθ1 z hz]
    · filter_upwards [hnb] with z hz
      simp [hũ, hθ1 z hz]
  have hR₂Ω : Metric.ball x₀ R₂ ⊆ Ω :=
    (Metric.ball_subset_ball (by
      have : R₁ ≤ ε := min_le_left _ _
      linarith)).trans hεΩ
  have hR₂ρ : Metric.ball x₀ R₂ ⊆ Metric.ball x₀ ρ :=
    Metric.ball_subset_ball (by
      have : R₁ ≤ ρ := min_le_right _ _
      linarith)
  have hPu : ∀ y ∈ Metric.ball x₀ R₂, diffOp A ã ũ y = 0 := by
    intro y hy
    rw [← hDu y (hR₂Ω hy)]
    simp only [diffOp]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [((hev y hy).1 α).eq_of_nhds, pderiv_eq_dT, pderiv_eq_dT,
      dT_congr_of_eventuallyEq (hev y hy).2]
  have hcoef : ∀ α ∈ A, ∀ y ∈ Metric.ball x₀ R₂, ∀ i,
      hsD i (ã α) y ≤ Ca0 * ((n : ℝ) * Ma0) ^ i * i.factorial := by
    intro α hα y hy i
    rw [hsD_congr_of_eventuallyEq ((hev y hy).1 α)]
    calc hsD i (a α) y ≤ (n : ℝ) ^ i * ‖iteratedFDeriv ℝ i (a α) y‖ :=
          hsD_le_norm_iteratedFDeriv i (a α) y
      _ ≤ (n : ℝ) ^ i * (Ca0 * Ma0 ^ i * i.factorial) := by
          gcongr; exact hcb α hα y (hR₂ρ hy) i
      _ = Ca0 * ((n : ℝ) * Ma0) ^ i * i.factorial := by ring

  have hx₀R₂ : x₀ ∈ Metric.ball x₀ R₂ := Metric.mem_ball_self hR₂0
  have hell0 : ∀ ξ : EuclideanSpace ℝ (Fin n), ξ ≠ 0 → prinSymbol A ã m x₀ ξ ≠ 0 := by
    intro ξ hξ
    have e : prinSymbol A ã m x₀ ξ = prinSymbol A a m x₀ ξ := by
      simp only [prinSymbol, hã, hθ1 x₀ hx₀R₂, Complex.ofReal_one, one_mul]
    rw [e]
    exact hell x₀ hx₀ ξ hξ
  obtain ⟨R₀, hR₀, C₀, hC₀, hE⟩ :=
    elliptic_estimate (Or.inl hn) hA (fun α hα ↦ (hãC α hα).continuous) hell0

  set R := min R₂ R₀ with hR
  have hR0 : 0 < R := lt_min hR₂0 hR₀
  obtain ⟨χ, hχ, hχc, h01, hχs, hχ1⟩ := exists_cutoff x₀ hR0
  have hUR₂ : Metric.ball x₀ R ⊆ Metric.ball x₀ R₂ := Metric.ball_subset_ball (min_le_left _ _)
  have hUR₀ : Metric.ball x₀ R ⊆ Metric.ball x₀ R₀ := Metric.ball_subset_ball (min_le_right _ _)
  obtain ⟨σ, CS, hCS, hsob⟩ := sobolev_pointwise (n := n)
  obtain ⟨K₁, hK₁0, hK₁⟩ := exists_norm_iteratedFDeriv_pow_le hχ hχc h01 (m + σ)
  set K : ℝ := max 1 (n : ℝ) ^ (m + σ) * K₁ with hKdef
  have hK0 : 0 ≤ K := by positivity
  have hK : ∀ (s i : ℕ) (x : EuclideanSpace ℝ (Fin n)), i ≤ m + σ → i ≤ s →
      hsD i (fun y ↦ ((χ y : ℂ)) ^ s) x ≤ K * (s : ℝ) ^ i * χ x ^ (s - i) := by
    intro s i x hi his
    have hni : (n : ℝ) ^ i ≤ max 1 (n : ℝ) ^ (m + σ) :=
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (le_max_right _ _) i).trans
        (pow_le_pow_right₀ (le_max_left _ _) hi)
    have hb := hK₁ s i x hi his
    have hχ0 := (h01 x).1
    calc hsD i (fun y ↦ ((χ y : ℂ)) ^ s) x
        ≤ (n : ℝ) ^ i * ‖iteratedFDeriv ℝ i (fun y ↦ ((χ y : ℂ)) ^ s) x‖ :=
          hsD_le_norm_iteratedFDeriv _ _ _
      _ ≤ max 1 (n : ℝ) ^ (m + σ) * (K₁ * (s : ℝ) ^ i * χ x ^ (s - i)) := by gcongr
      _ = K * (s : ℝ) ^ i * χ x ^ (s - i) := by rw [hKdef]; ring
  have hKm : ∀ (s i : ℕ) (x : EuclideanSpace ℝ (Fin n)), i ≤ m → i ≤ s →
      hsD i (fun y ↦ ((χ y : ℂ)) ^ s) x ≤ K * (s : ℝ) ^ i * χ x ^ (s - i) :=
    fun s i x hi his ↦ hK s i x (by omega) his
  have hE' : ∀ v : EuclideanSpace ℝ (Fin n) → ℂ, ContDiff ℝ ∞ v → HasCompactSupport v →
      tsupport v ⊆ Metric.ball x₀ R → l2n (hsD m v) ≤
        C₀ * (l2n (fun x ↦ ‖diffOp A ã v x‖) + ∑ j ∈ range m, l2n (hsD j v)) :=
    fun v h1 h2 h3 ↦ hE v h1 h2 (h3.trans hUR₀)
  obtain ⟨B, L, hB, hL, hN⟩ := weighted_derivative_bound hm hãC hA₀0 hA₀ hA hũC hũc
    Metric.isOpen_ball (fun y hy ↦ hPu y (hUR₂ hy)) hχ h01 hχs hCa0
    (by positivity : (0 : ℝ) ≤ (n : ℝ) * Ma0) (fun α hα y hy i ↦ hcoef α hα y (hUR₂ hy) i)
    hC₀ hE' hK0 hKm
  obtain ⟨C, M, hbound⟩ := exists_norm_iteratedFDeriv_le_of_wN hũC hũc hχ h01 hK0 hK
    (σ := σ) (by omega) hCS hsob hB hL hN
  have hhalf : Metric.ball x₀ (R / 2) ⊆ Metric.ball x₀ R₂ :=
    (Metric.ball_subset_ball (by linarith)).trans hUR₂
  refine analyticAt_of_norm_iteratedFDeriv_le (r := R / 2) (C := C) (M := M) (by positivity)
    (hu.mono (hhalf.trans hR₂Ω)) fun y hy k ↦ ?_
  rw [← (((hev y (hhalf hy)).2).iteratedFDeriv (𝕜 := ℝ) k).eq_of_nhds]
  exact hbound k y (hχ1 y hy)
end GroundTheory.Automorphic.Sobolev
