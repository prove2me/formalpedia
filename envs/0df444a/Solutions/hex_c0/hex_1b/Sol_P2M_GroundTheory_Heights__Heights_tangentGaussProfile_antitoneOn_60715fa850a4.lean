-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_tangentGaussProfile_antitoneOn_60715fa850a4
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-25T08:56:57.237877+00:00
-- url     : https://prove2.me/submissions/53a6d4ef-d9e0-48b2-81f6-e85b6042c58b

import Mathlib
import Definitions.hex_6c.hex_e1.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_StatementsLeadPlaneJac
import Definitions.hex_9d.hex_f8.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_StatementsLeadBlockGaussTail
import Definitions.hex_b8.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PTangentGaussMoment
import Theorems.hex_e0.hex_12.Thm_P2M_GroundTheory_Heights__Heights_tangentGauss_indicator_eq_3ffb47ec0d7b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace GroundTheory.Heights₂.Heights
theorem _root_.solution (n m : ℕ) :
    AntitoneOn (tangentGaussProfile n m) (Set.Ici 0) := by
  intro r hr s hs hrs
  unfold tangentGaussProfile
  refine lintegral_mono fun π => ?_
  simp only [tangentGauss_indicator_eq, abs_of_nonneg (Set.mem_Ici.1 hr),
    abs_of_nonneg (Set.mem_Ici.1 hs)]
  have key : s * ‖linProj π (firstCoordVec n)‖ < 1 → r * ‖linProj π (firstCoordVec n)‖ < 1 :=
    fun h => lt_of_le_of_lt (mul_le_mul_of_nonneg_right hrs (norm_nonneg _)) h
  gcongr
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (key h1) h2
  · exact zero_le_one
  · exact le_rfl
end GroundTheory.Heights₂.Heights
