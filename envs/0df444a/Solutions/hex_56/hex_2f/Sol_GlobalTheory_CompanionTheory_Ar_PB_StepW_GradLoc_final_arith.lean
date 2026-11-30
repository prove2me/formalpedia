-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.StepW.GradLoc.final_arith
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T09:14:42.325156+00:00
-- url     : https://prove2.me/submissions/397ca61f-6835-409d-bf63-dcb517b08c7f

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
theorem _root_.solution (T c₂ C r E : ℝ) (hT : 0 ≤ T) (hc : 0 ≤ c₂) (hC : 0 ≤ C) (hr : 1 ≤ r) (hE : 1 ≤ E) :
    T * r ^ (4 * C) * E + c₂ ≤ (T + c₂ + 4 * C) * r ^ (T + c₂ + 4 * C) * E := by
  set c := T + c₂ + 4 * C with hcdef
  have h1 : r ^ (4 * C) ≤ r ^ c := Real.rpow_le_rpow_of_exponent_le hr (by rw [hcdef]; linarith)
  have h2 : 1 ≤ r ^ c := Real.one_le_rpow hr (by rw [hcdef]; positivity)
  have hP : 0 ≤ r ^ c := by linarith
  calc T * r ^ (4 * C) * E + c₂ ≤ T * r ^ c * E + c₂ * (r ^ c * E) := by
        have a1 : T * r ^ (4 * C) * E ≤ T * r ^ c * E :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hT) (by linarith)
        have a2 : c₂ * 1 ≤ c₂ * (r ^ c * E) :=
          mul_le_mul_of_nonneg_left (by nlinarith) hc
        linarith
    _ ≤ c * r ^ c * E := by
        have : 0 ≤ 4 * C * (r ^ c * E) := by positivity
        rw [hcdef] at this ⊢
        nlinarith
end GlobalTheory.CompanionTheory.Ar.PB.StepW.GradLoc
