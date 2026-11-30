-- Prove2me | solution 1 for Formalism.MainNotions.TheoremBConstants.max_inv_mul_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T22:03:06.08215+00:00
-- url     : https://prove2.me/submissions/5963e21d-aa6b-4edc-b9a1-4d84fa2f460d

import Definitions.hex_58.hex_7a.Def_Formalism_FlagUnipotentLattices_AlgebraicIdentityHigherDegree
import Definitions.hex_96.hex_ed.Def_Formalism_FlagUnipotentLattices_BlockMinorAbsoluteFromExplicit
import Definitions.hex_23.hex_0b.Def_Formalism_FormalDegreeBessel_FinalDS
import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselShellMomentBounds
import Definitions.hex_ca.hex_6b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_FramesPt
import Definitions.hex_b8.hex_1c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_TheoremBConstants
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
open scoped InnerProductSpace
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.TheoremBConstants
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions Formalism.MainNotions.OnePlaceEstimates Formalism.MainNotions.BesselShellMomentBounds
variable {b : ℝ}
namespace Formalism.MainNotions.TheoremBConstants
theorem _root_.solution {c x : ℝ} (hc : 0 < c) (hx : x ≠ 0) :
    max 1 (1 / (c * x)) ≤ max 1 (1 / c) * max 1 (1 / |x|) := by
  have h1 : (1 : ℝ) ≤ max 1 (1 / c) := le_max_left _ _
  have h2 : (1 : ℝ) ≤ max 1 (1 / |x|) := le_max_left _ _
  have hx' : 0 < |x| := abs_pos.mpr hx
  apply max_le
  · nlinarith
  · calc 1 / (c * x) ≤ 1 / (c * |x|) := by
          rcases lt_or_gt_of_ne hx with h | h
          · have e1 : c * x < 0 := mul_neg_of_pos_of_neg hc h
            have e2 : 1 / (c * x) < 0 := div_neg_of_pos_of_neg one_pos e1
            have e3 : 0 < 1 / (c * |x|) := div_pos one_pos (mul_pos hc hx')
            linarith
          · rw [abs_of_pos h]
      _ = (1 / c) * (1 / |x|) := by rw [one_div_mul_one_div]
      _ ≤ max 1 (1 / c) * max 1 (1 / |x|) :=
        mul_le_mul (le_max_right _ _) (le_max_right _ _) (div_pos one_pos hx').le (by linarith)
end Formalism.MainNotions.TheoremBConstants
