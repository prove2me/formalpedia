-- Prove2me | solution 1 for GlobalTheory.GaussGauge.polyDeriv_eq_zero_of_mem_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T22:29:39.313087+00:00
-- url     : https://prove2.me/submissions/6bf7ee73-709f-4882-b808-8ef1457b2722

import Mathlib
import Definitions.hex_d7.hex_66.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_GCauchyStatement
import Definitions.hex_74.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_MemAnalyticAtZeroOfEventuallyDifferentiableAt
import Definitions.hex_8e.hex_e5.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsWeightedHomogeneousOfMemOrbitSpan
import Definitions.hex_a9.hex_92.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_PolyDerivVanishesOfTranslationInvariance
import Theorems.hex_9a.hex_88.Thm_GlobalTheory_GaussGauge_polyDeriv_eq_apolar
import Theorems.hex_80.hex_0e.Thm_GlobalTheory_GaussGauge_apolar_eq_zero_of_mem_span
import Theorems.hex_3b.hex_93.Thm_GlobalTheory_taylorDir_fderiv_sum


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
variable {σ : Type*} [Fintype σ] {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
namespace GlobalTheory.GaussGauge
theorem _root_.solution {ι : Type*} (v : ι → σ → ℂ) (u : σ → W) {G : W → ℂ}
    (hG : AnalyticAt ℂ G 0)
    (hv : ∀ k, ∀ᶠ w in 𝓝 (0 : W), fderiv ℂ G w (∑ s, v k s • u s) = 0) {P : MvPolynomial σ ℂ}
    (hP : P ∈ Ideal.span (Set.range fun k => ∑ s, v k s • (MvPolynomial.X s : MvPolynomial σ ℂ))) :
    polyDeriv P u G 0 = 0 := by
  rw [polyDeriv_eq_apolar]
  refine apolar_eq_zero_of_mem_span v _ (fun k => ?_) hP
  rw [← taylorDir_fderiv_sum u hG, taylorDir_congr u (g := 0) (hv k), taylorDir_zero]
end GlobalTheory.GaussGauge
