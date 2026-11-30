-- Prove2me | solution 1 for Formalism.MainNotions.FrameBoundFromBesselTorus.ratio_le_frameFactor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T12:43:20.975404+00:00
-- url     : https://prove2.me/submissions/5ca8d726-6fcb-4f0e-969d-71c657e6841e

import Definitions.hex_62.hex_12.Def_Formalism_SharpRestriction_CuspSpanNormBounds_StarVecMulDM
import Definitions.hex_e6.hex_e1.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RatioInvLeFrameFactor
import Theorems.hex_5e.hex_12.Thm_Formalism_MainNotions_FrameBoundFromBesselTorus_one_le_max_inv
import Theorems.hex_86.hex_45.Thm_Formalism_MainNotions_FrameBoundFromBesselTorus_pow_le_maxRpow
import Theorems.hex_19.hex_a4.Thm_Formalism_MainNotions_FrameBoundFromBesselTorus_frame_exps

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FrameBoundFromBesselTorus
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions Formalism.MainNotions.OnePlaceEstimates
variable {k r : ℕ} {κ τ : ℝ}
namespace Formalism.MainNotions.FrameBoundFromBesselTorus
theorem _root_.solution (hκ : 0 < κ) (hτ : 0 < τ) {Cf : ℝ} (hCf : 2 ≤ Cf) {c : ℕ}
    (hc : 2 * c ≤ r * (r + 1)) :
    (τ ^ (4 * (r + 1)) * κ ^ (2 * r * (r + 1) + 2 * c))⁻¹ ≤
      max κ κ⁻¹ ^ (Cf * ((2 * r + 2 : ℕ) : ℝ) ^ 2) * max τ τ⁻¹ ^ (Cf * ((2 * r + 2 : ℕ) : ℝ)) := by
  obtain ⟨e1, e2⟩ := frame_exps hCf hc
  rw [mul_inv, ← inv_pow, ← inv_pow, mul_comm ((τ⁻¹) ^ _)]
  exact mul_le_mul (pow_le_maxRpow hκ e2).2 (pow_le_maxRpow hτ e1).2 (by positivity)
    (Real.rpow_nonneg (zero_le_one.trans (one_le_max_inv hκ)) _)
end Formalism.MainNotions.FrameBoundFromBesselTorus
