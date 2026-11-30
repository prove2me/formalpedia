-- Prove2me | solution 1 for GlobalTheory.GaussGauge.apolar_monomial
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T19:49:29.974705+00:00
-- url     : https://prove2.me/submissions/ff841753-460e-4e94-ad8b-5db3ccc2b23e

import Mathlib
import Definitions.hex_d7.hex_66.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_GCauchyStatement
import Definitions.hex_74.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_MemAnalyticAtZeroOfEventuallyDifferentiableAt
import Definitions.hex_8e.hex_e5.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsWeightedHomogeneousOfMemOrbitSpan
import Definitions.hex_a9.hex_92.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_PolyDerivVanishesOfTranslationInvariance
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
variable {σ : Type*} [Fintype σ]
namespace GlobalTheory.GaussGauge
theorem _root_.solution (m : σ →₀ ℕ) (c : ℂ) (F : MvPowerSeries σ ℂ) :
    apolar (MvPolynomial.monomial m c) F =
      c * ((∏ i, (m i).factorial : ℕ) : ℂ) * MvPowerSeries.coeff m F := by
  have h : (MvPolynomial.monomial m c : MvPolynomial σ ℂ) =
      c • MvPolynomial.basisMonomials σ ℂ m := by
    simp [MvPolynomial.smul_monomial]
  rw [h, map_smul, apolar, Module.Basis.constr_basis]
  simp [mul_assoc]
end GlobalTheory.GaussGauge
