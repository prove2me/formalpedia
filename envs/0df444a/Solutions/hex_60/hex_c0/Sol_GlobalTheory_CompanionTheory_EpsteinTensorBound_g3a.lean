-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.EpsteinTensorBound.g3a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:42:28.017197+00:00
-- url     : https://prove2.me/submissions/4f0a85d5-8505-407a-ac4c-f0f51f14a8bd

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_ce.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EpsteinSeriesAbsoluteConvergence
import Theorems.hex_e6.hex_17.Thm_GlobalTheory_CompanionTheory_EpsteinTensorBound_continuous_of_mem
import Theorems.hex_b6.hex_ce.Thm_GlobalTheory_CompanionTheory_EpsteinTensorBound_exists_dominant

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
set_option synthInstance.maxSize 1000
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GL2Classical (realEmb realPart Gamma0Level archLift)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open scoped NumberField.AdeleRing ValuativeRel ENNReal ComplexConjugate SchwartzMap Classical nonZeroDivisors
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EpsteinTensorBound
open Ad3.R GroundTheory.Automorphic.Adele2 IdeleGroup
namespace GlobalTheory.CompanionTheory.EpsteinTensorBound
theorem _root_.solution : Ad3.R.G3a := by
  intro Φ hΦ
  refine ⟨continuous_of_mem hΦ, fun τ hτ ↦ ?_⟩
  obtain ⟨B, hB, hle⟩ := exists_dominant hΦ hτ
  refine ⟨∫⁻ z, ENNReal.ofReal (B z) ∂ideleMeasure ℚ, hB.lintegral_lt_top, fun κ ↦
    lintegral_mono fun z ↦ ?_⟩
  rw [← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (hle z κ.1 κ.2)
end GlobalTheory.CompanionTheory.EpsteinTensorBound
