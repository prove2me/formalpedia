-- Prove2me | solution 1 for Formalism.MainNotions.FrameBoundFromBesselTorus.pow_le_maxRpow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T12:33:42.05779+00:00
-- url     : https://prove2.me/submissions/76362749-ebca-4188-b3f7-ba9451e61b83

import Definitions.hex_62.hex_12.Def_Formalism_SharpRestriction_CuspSpanNormBounds_StarVecMulDM
import Definitions.hex_e6.hex_e1.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RatioInvLeFrameFactor
import Theorems.hex_5e.hex_12.Thm_Formalism_MainNotions_FrameBoundFromBesselTorus_one_le_max_inv
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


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
theorem _root_.solution {x : ℝ} (hx : 0 < x) {n : ℕ} {y : ℝ} (hny : (n : ℝ) ≤ y) :
    x ^ n ≤ max x x⁻¹ ^ y ∧ x⁻¹ ^ n ≤ max x x⁻¹ ^ y := by
  have h1 : max x x⁻¹ ^ n ≤ max x x⁻¹ ^ y := by
    rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le (one_le_max_inv hx) hny
  exact ⟨(pow_le_pow_left₀ hx.le (le_max_left _ _) n).trans h1,
    (pow_le_pow_left₀ (inv_pos.mpr hx).le (le_max_right _ _) n).trans h1⟩
end Formalism.MainNotions.FrameBoundFromBesselTorus
