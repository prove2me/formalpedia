-- Prove2me | solution 1 for GlobalTheory.GaussGauge.polyDeriv_exp_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T23:45:55.740222+00:00
-- url     : https://prove2.me/submissions/c860053c-da0f-4a9b-a7b3-65f36d99fb3b

import Mathlib
import Definitions.hex_d7.hex_66.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_GCauchyStatement
import Definitions.hex_74.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_MemAnalyticAtZeroOfEventuallyDifferentiableAt
import Definitions.hex_8e.hex_e5.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsWeightedHomogeneousOfMemOrbitSpan
import Definitions.hex_a9.hex_92.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_PolyDerivVanishesOfTranslationInvariance
import Theorems.hex_45.hex_f6.Thm_GlobalTheory_GaussGauge_polyDeriv_exp_mul_dir
import Theorems.hex_b2.hex_c8.Thm_GlobalTheory_GaussGauge_analyticAt_quad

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
theorem _root_.solution [DecidableEq σ] (P : MvPolynomial σ ℂ) (β : σ → σ → ℂ)
    (hP : ∑ s, ∑ t, β s t • MvPolynomial.pderiv s (MvPolynomial.pderiv t P) = 0)
    {G : (σ → ℂ) → ℂ} (hG : AnalyticAt ℂ G 0) :
    polyDeriv P (fun i => (Pi.single i 1 : σ → ℂ))
        (fun z => Complex.exp (∑ s, ∑ t, β s t * z s * z t) * G z) 0 =
      polyDeriv P (fun i => (Pi.single i 1 : σ → ℂ)) G 0 :=
  polyDeriv_exp_mul_dir P β hP _ (analyticAt_quad β 0)
    (fun z => by rw [← pi_eq_sum_univ' z]) hG
end GlobalTheory.GaussGauge
