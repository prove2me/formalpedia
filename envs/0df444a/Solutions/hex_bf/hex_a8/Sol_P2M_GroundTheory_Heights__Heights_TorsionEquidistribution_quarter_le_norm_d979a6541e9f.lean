-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_TorsionEquidistribution_quarter_le_norm_d979a6541e9f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:03:07.23713+00:00
-- url     : https://prove2.me/submissions/c810a2cd-77f9-47ff-a53c-bd7d754f00fe

import Mathlib
import Definitions.hex_17.hex_14.Def_GroundTheory_HeightsAndTheta_Heights_FactorialBounds_Statements
import Definitions.hex_e4.hex_cc.Def_GroundTheory_HeightsAndTheta_Heights_FactorialBounds_PTorsionEquidistribution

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
open MeasureTheory Filter Metric Set Topology
noncomputable section
open GroundTheory.Heights₂.Heights.TorsionEquidistribution
namespace GroundTheory.Heights₂.Heights.TorsionEquidistribution
theorem _root_.solution {t : ℝ} (h1 : 1 / 4 ≤ t) (h2 : t ≤ 3 / 4) :
    (1 / 4 : ℝ) ≤ ‖(t : AddCircle (1 : ℝ))‖ := by
  rw [UnitAddCircle.norm_eq]
  rcases le_or_gt (round t) 0 with h | h
  · have h' : (round t : ℝ) ≤ 0 := by exact_mod_cast h
    rw [abs_of_nonneg (by linarith)]; linarith
  · have h0 : (1 : ℤ) ≤ round t := h
    have h' : (1 : ℝ) ≤ round t := by exact_mod_cast h0
    rw [abs_of_nonpos (by linarith)]; linarith
end GroundTheory.Heights₂.Heights.TorsionEquidistribution
