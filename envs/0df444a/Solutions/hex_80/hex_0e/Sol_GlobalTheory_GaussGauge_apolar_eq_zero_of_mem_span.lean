-- Prove2me | solution 1 for GlobalTheory.GaussGauge.apolar_eq_zero_of_mem_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T21:37:41.797579+00:00
-- url     : https://prove2.me/submissions/c39f7084-bc39-4e9c-bca4-c7ca8b57b3a5

import Mathlib
import Definitions.hex_d7.hex_66.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_GCauchyStatement
import Definitions.hex_74.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_MemAnalyticAtZeroOfEventuallyDifferentiableAt
import Definitions.hex_8e.hex_e5.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsWeightedHomogeneousOfMemOrbitSpan
import Definitions.hex_a9.hex_92.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_PolyDerivVanishesOfTranslationInvariance
import Theorems.hex_41.hex_f1.Thm_GlobalTheory_GaussGauge_apolar_X_mul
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
variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
namespace GlobalTheory.GaussGauge
theorem _root_.solution {ι : Type*} (v : ι → σ → ℂ) (F : MvPowerSeries σ ℂ)
    (hF : ∀ k, ∑ s, v k s • MvPowerSeries.pderiv ℂ s F = 0) {P : MvPolynomial σ ℂ}
    (hP : P ∈ Ideal.span (Set.range fun k => ∑ s, v k s • (MvPolynomial.X s : MvPolynomial σ ℂ))) :
    apolar P F = 0 := by
  suffices h : ∀ Q, apolar (P * Q) F = 0 by simpa using h 1
  induction hP using Submodule.span_induction with
  | mem P hP =>
    obtain ⟨k, rfl⟩ := hP
    intro Q
    have h := congrArg (apolar Q) (hF k)
    simp only [map_sum, map_smul, map_zero] at h
    rw [← h]
    simp only [Finset.sum_mul, map_sum, smul_mul_assoc, map_smul, LinearMap.sum_apply,
      LinearMap.smul_apply, apolar_X_mul]
  | zero => simp
  | add P P' _ _ h h' => intro Q; rw [add_mul, map_add, LinearMap.add_apply, h, h', add_zero]
  | smul a P _ h => intro Q; rw [smul_eq_mul, mul_comm a, mul_assoc, h]
end GlobalTheory.GaussGauge
