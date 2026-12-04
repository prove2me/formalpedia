-- Prove2me | solution 1 for GlobalTheory.GaussPairing.integrable_integrand
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T07:00:50.479121+00:00
-- url     : https://prove2.me/submissions/ede6013d-5d68-4982-acd0-24c16b70a9c7

import Mathlib
import Definitions.hex_0f.hex_84.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PairInfApply
import Definitions.hex_41.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GaussianPairingIntegralContDiffNeZeroDiag
import Theorems.hex_bd.hex_07.Thm_GlobalTheory_GaussPairing_integrable_norm_pow_mul_exp
import Theorems.hex_a6.hex_0b.Thm_GlobalTheory_GaussPairing_norm_integrand_le
import Theorems.hex_43.hex_eb.Thm_GlobalTheory_GaussPairing_continuous_integrand

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
noncomputable section
open GlobalTheory GlobalTheory.GaussPairing
open Metric Filter Topology
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
variable [MeasurableSpace V] [BorelSpace V] (μ : Measure V) [μ.IsAddHaarMeasure]
namespace GlobalTheory.GaussPairing
theorem _root_.solution {B : V →L[ℝ] V →L[ℝ] ℂ} {ε : ℝ} (hε : 0 < ε)
    (hB : ∀ x, (B x x).re ≤ -(ε * ‖x‖ ^ 2)) (ys : List (V →L[ℝ] V →L[ℝ] ℂ)) :
    Integrable (fun x => Complex.exp (B x x) * diagProd ys x) μ :=
  ((integrable_norm_pow_mul_exp μ _ hε).const_mul _).mono'
    (continuous_integrand B ys).aestronglyMeasurable (Eventually.of_forall (norm_integrand_le hB ys))
end GlobalTheory.GaussPairing
