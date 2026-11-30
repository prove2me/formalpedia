-- Prove2me | solution 1 for GlobalTheory.GaussGauge.quad_balCoeff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T21:26:16.293158+00:00
-- url     : https://prove2.me/submissions/0cf56a20-5a92-4271-8ea0-3369d7eecf6d

import Mathlib
import Definitions.hex_d7.hex_66.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_GCauchyStatement
import Definitions.hex_74.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_MemAnalyticAtZeroOfEventuallyDifferentiableAt
import Definitions.hex_8e.hex_e5.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsWeightedHomogeneousOfMemOrbitSpan
import Definitions.hex_a9.hex_92.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_PolyDerivVanishesOfTranslationInvariance
import Theorems.hex_53.hex_54.Thm_GlobalTheory_GaussGauge_sum_balCoeff_smul
import Theorems.hex_47.hex_52.Thm_GlobalTheory_lineDerivList_nil
import Theorems.hex_40.hex_19.Thm_GlobalTheory_lineDerivList_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.lineDerivList_nil
attribute [local simp] GlobalTheory.lineDerivList_zero



set_option autoImplicit false
open Filter Topology
open ReciprocityTheory.ChartRestriction.G.I2 (polyDeriv)
open GlobalTheory GlobalTheory.GaussGauge
open GlobalTheory.Harm
variable {T κ : Type*} {p q : ℕ} [Fintype T] [Fintype κ]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
namespace GlobalTheory.GaussGauge
theorem _root_.solution [DecidableEq T] [DecidableEq κ] (γ : T → Fin p → Fin q → ℂ)
    (z : Var T p q κ → ℂ) :
    ∑ s, ∑ s', balCoeff γ s s' * z s * z s' =
      ∑ t, ∑ a, ∑ b, ∑ k, γ t a b * z (xVar t a k) * z (yVar t b k) := by
  simpa only [smul_eq_mul, mul_assoc] using sum_balCoeff_smul γ fun s s' => z s * z s'
end GlobalTheory.GaussGauge
