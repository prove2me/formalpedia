-- Prove2me | solution 1 for GlobalTheory.GaussGauge.polyDeriv_eq_apolar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T21:53:20.847907+00:00
-- url     : https://prove2.me/submissions/d9a0a255-1098-41c1-93b4-50948a527ebc

import Mathlib
import Definitions.hex_d7.hex_66.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_GCauchyStatement
import Definitions.hex_74.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_MemAnalyticAtZeroOfEventuallyDifferentiableAt
import Definitions.hex_8e.hex_e5.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsWeightedHomogeneousOfMemOrbitSpan
import Definitions.hex_a9.hex_92.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_PolyDerivVanishesOfTranslationInvariance
import Theorems.hex_e1.hex_86.Thm_GlobalTheory_GaussGauge_apolar_apply
import Theorems.hex_ff.hex_5f.Thm_GlobalTheory_dirPolyDeriv_eq_sum_coeff_taylorDir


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
variable {σ : Type*} [Fintype σ]
variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
namespace GlobalTheory.GaussGauge
theorem _root_.solution (P : MvPolynomial σ ℂ) (u : σ → W) (f : W → ℂ) :
    polyDeriv P u f 0 = apolar P (taylorDir u f) := by
  rw [apolar_apply, dirPolyDeriv_eq_sum_coeff_taylorDir]
end GlobalTheory.GaussGauge
