-- Prove2me | solution 1 for GlobalTheory.GaussGauge.polyDeriv_eq_zero_x_of_fderiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T23:09:26.667024+00:00
-- url     : https://prove2.me/submissions/867387be-f8f2-492d-80e2-5d535119a6b5

import Mathlib
import Definitions.hex_d7.hex_66.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_GCauchyStatement
import Definitions.hex_74.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_MemAnalyticAtZeroOfEventuallyDifferentiableAt
import Definitions.hex_8e.hex_e5.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsWeightedHomogeneousOfMemOrbitSpan
import Definitions.hex_a9.hex_92.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_PolyDerivVanishesOfTranslationInvariance
import Theorems.hex_8f.hex_43.Thm_GlobalTheory_GaussGauge_rowBlockLeadingMinorProduct_mem_ideal_first
import Theorems.hex_6d.hex_b3.Thm_GlobalTheory_GaussGauge_polyDeriv_eq_zero_of_mem_span_comb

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
theorem _root_.solution {c : T → Fin p → ℕ} {c' : T → Fin q → ℕ}
    {P : Poly ℂ T p q κ} (hP : P ∈ minorSpan κ c c') {t : T} {i : Fin p} (hc : 1 ≤ c t i)
    {v : Fin p → ℂ} (hv0 : v ≠ 0) (hv : ∀ a, i < a → v a = 0) (u : Var T p q κ → W) {G : W → ℂ}
    (hG : AnalyticAt ℂ G 0)
    (hd : ∀ k, ∀ᶠ w in 𝓝 (0 : W), fderiv ℂ G w (∑ a, v a • u (xVar t a k)) = 0) :
    polyDeriv P u G 0 = 0 := by
  refine polyDeriv_eq_zero_of_mem_span_comb v (fun k a => xVar t a k) u hG hd ?_
  refine (Submodule.span_le (p := Submodule.restrictScalars ℂ (Ideal.span _))).2 ?_ hP
  rintro _ ⟨x, rfl⟩
  refine rowBlockLeadingMinorProduct_mem_ideal_first (I := Ideal.span _) c' hc hv0 hv (fun k => ?_) _ _
  exact Ideal.subset_span ⟨k, rfl⟩
end GlobalTheory.GaussGauge
