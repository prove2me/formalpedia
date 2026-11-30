-- Prove2me | solution 1 for GlobalTheory.GaussGauge.polyDeriv_eq_zero_of_mem_span_comb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T22:53:02.770565+00:00
-- url     : https://prove2.me/submissions/03c6c302-91be-4a16-b846-16359cc853a9

import Mathlib
import Definitions.hex_d7.hex_66.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_GCauchyStatement
import Definitions.hex_74.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_MemAnalyticAtZeroOfEventuallyDifferentiableAt
import Definitions.hex_8e.hex_e5.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsWeightedHomogeneousOfMemOrbitSpan
import Definitions.hex_a9.hex_92.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_PolyDerivVanishesOfTranslationInvariance
import Theorems.hex_97.hex_0a.Thm_GlobalTheory_GaussGauge_polyDeriv_eq_zero_of_mem_span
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
theorem _root_.solution {σ ι α : Type*} [Fintype σ] [Fintype α] (v : α → ℂ)
    (l : ι → α → σ) (u : σ → W) {G : W → ℂ} (hG : AnalyticAt ℂ G 0)
    (hv : ∀ k, ∀ᶠ w in 𝓝 (0 : W), fderiv ℂ G w (∑ a, v a • u (l k a)) = 0) {P : MvPolynomial σ ℂ}
    (hP : P ∈ Ideal.span
      (Set.range fun k => ∑ a, v a • (MvPolynomial.X (l k a) : MvPolynomial σ ℂ))) :
    polyDeriv P u G 0 = 0 := by
  classical
  have key {M : Type _} [AddCommMonoid M] [Module ℂ M] (f : σ → M) (k : ι) :
      ∑ s, (∑ a, if l k a = s then v a else 0) • f s = ∑ a, v a • f (l k a) := by
    simp only [Finset.sum_smul]
    rw [Finset.sum_comm]
    simp [ite_smul]
  have key' (f : σ → MvPolynomial σ ℂ) (k : ι) :
      ∑ s, (∑ a, if l k a = s then v a else 0) • f s = ∑ a, v a • f (l k a) := by
    simp only [Finset.sum_smul]
    rw [Finset.sum_comm]
    simp [ite_smul]
  refine polyDeriv_eq_zero_of_mem_span (fun k s => ∑ a, if l k a = s then v a else 0) u hG
    (fun k => by rw [key]; exact hv k) ?_
  simpa only [key'] using hP
end GlobalTheory.GaussGauge
