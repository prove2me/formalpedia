-- Prove2me | solution 1 for GlobalTheory.GaussGauge.span_le_minorSpan
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T21:55:33.479852+00:00
-- url     : https://prove2.me/submissions/cf52c885-e94b-41c4-9fe0-9e5ac2d82835

import Mathlib
import Definitions.hex_d7.hex_66.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_GCauchyStatement
import Definitions.hex_74.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_MemAnalyticAtZeroOfEventuallyDifferentiableAt
import Definitions.hex_8e.hex_e5.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsWeightedHomogeneousOfMemOrbitSpan
import Definitions.hex_a9.hex_92.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_PolyDerivVanishesOfTranslationInvariance
import Theorems.hex_df.hex_32.Thm_GlobalTheory_GaussGauge_minorProd_mem_minorSpan

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology
open ReciprocityTheory.ChartRestriction.G.I2 (polyDeriv)
open GlobalTheory GlobalTheory.GaussGauge
open GlobalTheory.Harm
variable {T κ : Type*} {p q : ℕ} [Fintype T] [Fintype κ]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
namespace GlobalTheory.GaussGauge
theorem _root_.solution {c : T → Fin p → ℕ} {c' : T → Fin q → ℕ} {S : Set (Poly ℂ T p q κ)}
    (hS : ∀ Q ∈ S, ∃ ε φ, Q = minorProd c c' ε φ) : Submodule.span ℂ S ≤ minorSpan κ c c' :=
  Submodule.span_le.2 fun Q hQ => by
    obtain ⟨ε, φ, rfl⟩ := hS Q hQ
    exact minorProd_mem_minorSpan c c' ε φ
end GlobalTheory.GaussGauge
