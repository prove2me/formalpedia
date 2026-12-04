-- Prove2me | solution 1 for GlobalTheory.T.matrix_coefficient_integrable_square
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T14:49:10.071096+00:00
-- url     : https://prove2.me/submissions/ce59e757-7a25-49dc-92c7-c764d2aec8fe

import Mathlib
import Definitions.hex_ba.hex_d9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MatrixCoefficientIntegrableSquare
import Mathlib
import Definitions.hex_f0.hex_82.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsNormEmbId
import Definitions.hex_6d.hex_da.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MatrixCoefficientIntegrableSquareStatement
import Theorems.hex_22.hex_38.Thm_GlobalTheory_CompanionTheory_GodementCoeff_sq_integrable_and_bound


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GlobalTheory.CompanionTheory.UnitaryFramesMetricPeriods
open scoped InnerProductSpace
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [LocallyCompactSpace Γ]
    [SecondCountableTopology Γ] [MeasurableSpace Γ] [BorelSpace Γ] (ν : Measure Γ) [ν.IsHaarMeasure] [ν.IsMulRightInvariant]
    {B : Type} [NormedAddCommGroup B] [InnerProductSpace ℂ B] [CompleteSpace B] (ρ : Γ → (B →L[ℂ] B)), IsU ρ → ∀ v : B, Integrable (fun g => ⟪v, ρ g v⟫_ℂ) ν → ∀ b : B,
    Integrable (fun g => ‖⟪b, ρ g v⟫_ℂ‖ ^ 2) ν ∧
    ∫ g, ‖⟪b, ρ g v⟫_ℂ‖ ^ 2 ∂ν ≤ (∫ g, ‖⟪v, ρ g v⟫_ℂ‖ ∂ν) * ‖b‖ ^ 2 := by
  first | exact @GlobalTheory.CompanionTheory.GodementCoeff.sq_integrable_and_bound | exact GlobalTheory.CompanionTheory.GodementCoeff.sq_integrable_and_bound | (intros; apply GlobalTheory.CompanionTheory.GodementCoeff.sq_integrable_and_bound <;> assumption)
end _root_.GlobalTheory.T
