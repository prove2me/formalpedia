-- Prove2me | solution 1 for Formalism.MainNotions.S.Pv.Frames.conjI_eq_self
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T07:06:38.400203+00:00
-- url     : https://prove2.me/submissions/11f2e33e-654f-454f-bd07-c9e54789d714

import Definitions.hex_2e.hex_ed.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RootMeasBig
import Definitions.hex_24.hex_52.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_FramesTor
import Theorems.hex_e9.hex_90.Thm_Formalism_MainNotions_S_Pv_Frames_dT_unit
import Theorems.hex_d5.hex_26.Thm_Formalism_MainNotions_S_Pv_Frames_conjI_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Pv Formalism.MainNotions.S.Pv.Frames
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S
namespace Formalism.MainNotions.S.Pv.Frames
theorem _root_.solution {k r : ℕ} {M : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ}
    (h : ∀ i j, M i j ≠ 0 → dT k r i = dT k r j) : tTi k r * M * tT k r = M := by
  ext i j
  rw [conjI_apply]
  by_cases hM : M i j = 0
  · rw [hM, mul_zero, zero_mul]
  · rw [h i j hM, mul_comm (star (dT k r j)) (M i j), mul_assoc, dT_unit, mul_one]
end Formalism.MainNotions.S.Pv.Frames
