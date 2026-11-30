-- Prove2me | solution 1 for GlobalTheory.GaussGauge.rowBlockLeadingMinorProduct_mem_ideal_first
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T20:59:16.831237+00:00
-- url     : https://prove2.me/submissions/fe825c94-f45b-480f-820a-c86964940135

import Mathlib
import Definitions.hex_d7.hex_66.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_GCauchyStatement
import Definitions.hex_74.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_MemAnalyticAtZeroOfEventuallyDifferentiableAt
import Definitions.hex_8e.hex_e5.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsWeightedHomogeneousOfMemOrbitSpan
import Definitions.hex_a9.hex_92.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_PolyDerivVanishesOfTranslationInvariance
import Theorems.hex_be.hex_98.Thm_GlobalTheory_GaussGauge_det_rowForm_mem
import Theorems.hex_1b.hex_34.Thm_GlobalTheory_GaussGauge_sum_lead_smul
import Theorems.hex_0d.hex_4e.Thm_GlobalTheory_GaussGauge_lead_ne_zero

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
theorem _root_.solution {c : T → Fin p → ℕ} (c' : T → Fin q → ℕ) {t : T} {i : Fin p}
    (hc : 1 ≤ c t i) {v : Fin p → ℂ} (hv0 : v ≠ 0) (hv : ∀ a, i < a → v a = 0)
    {I : Ideal (Poly ℂ T p q κ)} (hI : ∀ k, ∑ a, v a • MvPolynomial.X (xVar t a k) ∈ I)
    (ε : T → Fin p → κ → ℂ) (φ : T → Fin q → κ → ℂ) : minorProd c c' ε φ ∈ I := by
  have h : (xMinor t i (ε t) : Poly ℂ T p q κ) ∈ I :=
    det_rowForm_mem t (fun a => Sum.inl (lead i a)) _ (lead_ne_zero i hv0 hv) fun k => by
      rw [sum_lead_smul i hv fun a => (MvPolynomial.X (xVar t a k) : Poly ℂ T p q κ)]
      exact hI k
  refine Ideal.mem_of_dvd I ?_ h
  exact ((dvd_pow_self _ (by omega)).trans (Finset.dvd_prod_of_mem
    (fun i => xMinor t i (ε t) ^ c t i) (Finset.mem_univ i))).mul_right _ |>.trans
    (Finset.dvd_prod_of_mem (fun t : T => ((∏ i : Fin p, xMinor t i (ε t) ^ c t i) *
      ∏ i : Fin q, yMinor t i (φ t) ^ c' t i : Poly ℂ T p q κ)) (Finset.mem_univ t))
end GlobalTheory.GaussGauge
