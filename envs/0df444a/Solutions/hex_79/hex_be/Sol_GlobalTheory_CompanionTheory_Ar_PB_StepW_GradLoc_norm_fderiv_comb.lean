-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.StepW.GradLoc.norm_fderiv_comb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T09:14:54.050767+00:00
-- url     : https://prove2.me/submissions/8963dd77-6a2e-4c8b-a8aa-b74d380d8071

import Mathlib
import Definitions.hex_3a.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HasStepCharts
import Definitions.hex_8e.hex_70.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SelM
import Definitions.hex_94.hex_71.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsClosedSectionBoundary
import Definitions.hex_f3.hex_95.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LinearIndependentMulSelM
import Definitions.hex_c1.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_GramMatrixSubScalarPosSemidefStatement
import Definitions.hex_0f.hex_53.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagGapHolomorphicPullbackFourth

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
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Φ : Type} [Field Φ]
  {y : (Σ k, ι k) → Φ} {Ψ : Type} {N j n : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.PB.StepW.GradLoc
theorem _root_.solution {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (t₁ t₂ t₃ B : E → ℝ) (u : E)
    (T c : ℝ) (h₁ : DifferentiableAt ℝ t₁ u ∧ ‖fderiv ℝ t₁ u‖ ≤ T)
    (h₂ : DifferentiableAt ℝ t₂ u ∧ ‖fderiv ℝ t₂ u‖ ≤ T)
    (h₃ : DifferentiableAt ℝ t₃ u ∧ ‖fderiv ℝ t₃ u‖ ≤ T)
    (h₄ : DifferentiableAt ℝ B u ∧ ‖fderiv ℝ B u‖ ≤ c) :
    ‖fderiv ℝ (fun y => (1 / 2) * (t₁ y + t₂ y + t₃ y) + B y) u‖ ≤ 2 * T + c := by
  have hs := ((h₁.1.hasFDerivAt.add h₂.1.hasFDerivAt).add h₃.1.hasFDerivAt).const_mul (1 / 2 : ℝ)
  have hd := (hs.add h₄.1.hasFDerivAt).fderiv
  have hT : 0 ≤ T := (norm_nonneg _).trans h₁.2
  have e : (fun y => (1 / 2) * (t₁ y + t₂ y + t₃ y) + B y) =
      (fun y => (1 / 2 : ℝ) * ((t₁ + t₂ + t₃) y)) + B := rfl
  rw [e, hd]
  refine (norm_add_le _ _).trans ?_
  have n1 : ‖(1 / 2 : ℝ) • (fderiv ℝ t₁ u + fderiv ℝ t₂ u + fderiv ℝ t₃ u)‖ ≤ 2 * T := by
    rw [norm_smul]
    have := norm_add₃_le (a := fderiv ℝ t₁ u) (b := fderiv ℝ t₂ u) (c := fderiv ℝ t₃ u)
    have h' : ‖(1 / 2 : ℝ)‖ = 1 / 2 := by norm_num
    rw [h']
    linarith [h₁.2, h₂.2, h₃.2]
  linarith [h₄.2]
end GlobalTheory.CompanionTheory.Ar.PB.StepW.GradLoc
