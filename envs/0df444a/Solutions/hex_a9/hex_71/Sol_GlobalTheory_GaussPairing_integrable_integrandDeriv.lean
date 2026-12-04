-- Prove2me | solution 1 for GlobalTheory.GaussPairing.integrable_integrandDeriv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T06:57:17.095921+00:00
-- url     : https://prove2.me/submissions/d72cea40-8a62-41b8-a3f9-2a9f8841a9cf

import Mathlib
import Definitions.hex_0f.hex_84.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PairInfApply
import Definitions.hex_41.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GaussianPairingIntegralContDiffNeZeroDiag
import Theorems.hex_f2.hex_68.Thm_GlobalTheory_GaussPairing_continuous_evalDiag
import Theorems.hex_bd.hex_07.Thm_GlobalTheory_GaussPairing_integrable_norm_pow_mul_exp
import Theorems.hex_43.hex_eb.Thm_GlobalTheory_GaussPairing_continuous_integrand
import Theorems.hex_2a.hex_2f.Thm_GlobalTheory_GaussPairing_norm_integrandDeriv_le
import Theorems.hex_ff.hex_1a.Thm_GlobalTheory_AdelicU_IsModerate_smul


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
    Integrable (integrandDeriv ys B) μ :=
  ((integrable_norm_pow_mul_exp μ _ hε).const_mul _).mono'
    (((continuous_integrand B ys).smul continuous_evalDiag).aestronglyMeasurable)
    (Eventually.of_forall (norm_integrandDeriv_le hB ys))
end GlobalTheory.GaussPairing
