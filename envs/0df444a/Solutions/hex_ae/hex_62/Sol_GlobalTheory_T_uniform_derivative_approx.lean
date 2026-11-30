-- Prove2me | solution 1 for GlobalTheory.T.uniform_derivative_approx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T02:21:11.400231+00:00
-- url     : https://prove2.me/submissions/da3505ae-96f7-4a2c-a2ef-ba4e2ab78135

import Mathlib
import Definitions.hex_fe.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformDerivativeApprox
import Mathlib
import Definitions.hex_d8.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformDerivativeApproxStatement
import Theorems.hex_c4.hex_c4.Thm_GlobalTheory_fibre_fderiv_uniformly_near_id


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Set Metric
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (F : E × E → E) (U : Set (E × E)), IsOpen U → ContDiffOn ℝ 1 F U → ∀ (K : Set E), IsCompact K → (∀ z ∈ K, (z, (0 : E)) ∈ U) → (∀ z ∈ K, ∀ η : E, HasDerivAt (fun s : ℝ => F (z, s • η)) η 0) → ∀ (ε : ℝ), 0 < ε → ∃ δ > 0, ∃ L : E → E → E →L[ℝ] E, ∀ z ∈ K, ∀ η : E, ‖η‖ ≤ δ → (z, η) ∈ U ∧ HasFDerivAt (fun η' => F (z, η')) (L z η) η ∧ ‖L z η - ContinuousLinearMap.id ℝ E‖ ≤ ε := by
  first | exact @GlobalTheory.fibre_fderiv_uniformly_near_id | exact GlobalTheory.fibre_fderiv_uniformly_near_id | (intros; apply GlobalTheory.fibre_fderiv_uniformly_near_id <;> assumption)
end _root_.GlobalTheory.T
