-- Prove2me | solution 1 for CVQKD.TraceClass.HermitianTC.densityIntegral_operator_mono
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:16:44.530833+00:00
-- url     : https://prove2.me/submissions/fafb9a13-d394-41d2-949b-633b4068efbd

import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_12.hex_93.Def_CVQKD_TraceClass_PositiveIntegral
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm

noncomputable section

/-! Operator order and finite sums for the actual positive density integral. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder
open MeasureTheory TopologicalSpace
open CVQKD
open CVQKD.TraceClass
open CVQKD.TraceClass.HermitianTC
open ContinuousLinearMap
variable {X H G J : Type*} [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

theorem solution [SeparableSpace H] {f g : X → HermitianTC H}
    (hf : Integrable f μ) (hg : Integrable g μ)
    (hfp : ∀ᵐ x ∂μ, Positive (f x)) (hgp : ∀ᵐ x ∂μ, Positive (g x))
    (hfg : ∀ᵐ x ∂μ, operator (f x) ≤ operator (g x)) :
    operator (densityIntegral f μ) ≤ operator (densityIntegral g μ) := by
  rw [densityIntegral_operator hf hfp, densityIntegral_operator hg hgp]
  exact integral_mono_ae (ambient_integrable hf) (ambient_integrable hg) hfg
