-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.StepW.GradLoc.frame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T09:46:21.770345+00:00
-- url     : https://prove2.me/submissions/e485fbf9-8eb8-4183-9f75-68198a3c96be

import Mathlib
import Definitions.hex_3a.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HasStepCharts
import Definitions.hex_8e.hex_70.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SelM
import Definitions.hex_94.hex_71.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsClosedSectionBoundary
import Definitions.hex_f3.hex_95.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LinearIndependentMulSelM
import Definitions.hex_c1.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_GramMatrixSubScalarPosSemidefStatement
import Definitions.hex_0f.hex_53.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagGapHolomorphicPullbackFourth
import Theorems.hex_82.hex_c5.Thm_GlobalTheory_CompanionTheory_Ar_PB_StepW_GradLoc_invlow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.StepW GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
open scoped ContDiff
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.StepW GlobalTheory.CompanionTheory.Ar.PB.StepW.GradLoc
namespace GlobalTheory.CompanionTheory.Ar.PB.StepW.GradLoc
theorem _root_.solution : ∀ (N e : ℕ) (A : (Fin e → ℂ) → Matrix (Fin N) (Fin N) ℂ) (u₀ : Fin e → ℂ), (∀ p q, AnalyticAt ℂ (fun y => A y p q) u₀) → (A u₀).det ≠ 0 → ∃ b a₀ : ℝ, 1 ≤ b ∧ 0 < a₀ ∧ a₀ ≤ 1 ∧ ∀ᶠ u in nhds u₀, (∀ p q, DifferentiableAt ℝ (fun y => A y p q) u ∧ ‖A u p q‖ ≤ b ∧ ‖fderiv ℝ (fun y => A y p q) u‖ ≤ b) ∧ ((A u)ᴴ * A u - (a₀ : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)).PosSemidef := by
  intro N e A u₀ hA hdet
  have hC : ∀ p q, ContDiffAt ℝ 2 (fun y => A y p q) u₀ := fun p q =>
    ((hA p q).contDiffAt (n := 2)).restrict_scalars ℝ
  have hAc : ContinuousAt A u₀ :=
    continuousAt_pi.2 fun p => continuousAt_pi.2 fun q => (hA p q).continuousAt
  have hTc : ContinuousAt (fun u => (A u)⁻¹) u₀ :=
    ContinuousAt.comp (g := fun M : Matrix (Fin N) (Fin N) ℂ => M⁻¹) (continuousAt_matrix_inv (A u₀)
      (by rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ hdet)) hAc
  have hTe : ∀ p q, ContinuousAt (fun u => (A u)⁻¹ p q) u₀ := fun p q =>
    (continuous_apply_apply p q).continuousAt.comp hTc
  obtain ⟨b, hbdef⟩ : ∃ b : ℝ, b = 1 + ∑ p, ∑ q, (‖A u₀ p q‖ + ‖fderiv ℝ (fun y => A y p q) u₀‖ + ‖(A u₀)⁻¹ p q‖ + 1) := ⟨_, rfl⟩
  have hterm : ∀ p q, ‖A u₀ p q‖ + ‖fderiv ℝ (fun y => A y p q) u₀‖ + ‖(A u₀)⁻¹ p q‖ + 1 ≤ b := fun p q => by
    have h1 := Finset.single_le_sum (f := fun q => ‖A u₀ p q‖ + ‖fderiv ℝ (fun y => A y p q) u₀‖ + ‖(A u₀)⁻¹ p q‖ + 1)
      (fun _ _ => by positivity) (Finset.mem_univ q)
    have h2 := Finset.single_le_sum (f := fun p => ∑ q, (‖A u₀ p q‖ + ‖fderiv ℝ (fun y => A y p q) u₀‖ + ‖(A u₀)⁻¹ p q‖ + 1))
      (fun _ _ => by positivity) (Finset.mem_univ p)
    rw [hbdef]; linarith
  have hb1 : 1 ≤ b := by
    rw [hbdef]
    have : 0 ≤ ∑ p, ∑ q, (‖A u₀ p q‖ + ‖fderiv ℝ (fun y => A y p q) u₀‖ + ‖(A u₀)⁻¹ p q‖ + 1) := by positivity
    linarith
  have hent : ∀ p q, ∀ᶠ u in nhds u₀, DifferentiableAt ℝ (fun y => A y p q) u ∧ ‖A u p q‖ ≤ b ∧
      ‖fderiv ℝ (fun y => A y p q) u‖ ≤ b ∧ ‖(A u)⁻¹ p q‖ ≤ b := fun p q => by
    have ht := hterm p q
    have n1 := norm_nonneg (A u₀ p q)
    have n2 := norm_nonneg (fderiv ℝ (fun y => A y p q) u₀)
    have n3 := norm_nonneg ((A u₀)⁻¹ p q)
    have e1 := (hC p q).eventually (by simp)
    have e2 := (hA p q).continuousAt.norm.eventually_lt (continuousAt_const (y := b)) (show ‖A u₀ p q‖ < b by linarith)
    have e3 := ((hC p q).fderiv_right (m := 1) (by norm_num)).continuousAt.norm.eventually_lt
      (continuousAt_const (y := b)) (by linarith)
    have e4 := (hTe p q).norm.eventually_lt (continuousAt_const (y := b)) (show ‖(A u₀)⁻¹ p q‖ < b by linarith)
    filter_upwards [e1, e2, e3, e4] with u h1 h2 h3 h4
    exact ⟨h1.differentiableAt (by simp), h2.le, h3.le, h4.le⟩
  have hall : ∀ᶠ u in nhds u₀, ∀ p q, DifferentiableAt ℝ (fun y => A y p q) u ∧ ‖A u p q‖ ≤ b ∧
      ‖fderiv ℝ (fun y => A y p q) u‖ ≤ b ∧ ‖(A u)⁻¹ p q‖ ≤ b :=
    eventually_all.2 fun p => eventually_all.2 fun q => hent p q
  have hdc : ContinuousAt (fun u => (A u).det) u₀ :=
    ContinuousAt.comp (g := fun M : Matrix (Fin N) (Fin N) ℂ => M.det) (Continuous.matrix_det continuous_id).continuousAt hAc
  have hdn : ∀ᶠ u in nhds u₀, (A u).det ≠ 0 := hdc.eventually_ne hdet
  have hD : 1 ≤ (N : ℝ) ^ 2 * b ^ 2 + 1 := by nlinarith [sq_nonneg ((N : ℝ) * b)]
  refine ⟨b, ((N : ℝ) ^ 2 * b ^ 2 + 1)⁻¹, hb1, by positivity, inv_le_one_of_one_le₀ hD, ?_⟩
  filter_upwards [hall, hdn] with u h1 h2
  refine ⟨fun p q => ⟨(h1 p q).1, (h1 p q).2.1, (h1 p q).2.2.1⟩, ?_⟩
  exact invlow N (A u) (A u)⁻¹ b (by linarith) (Matrix.nonsing_inv_mul _ h2.isUnit) fun p q => (h1 p q).2.2.2
end GlobalTheory.CompanionTheory.Ar.PB.StepW.GradLoc
