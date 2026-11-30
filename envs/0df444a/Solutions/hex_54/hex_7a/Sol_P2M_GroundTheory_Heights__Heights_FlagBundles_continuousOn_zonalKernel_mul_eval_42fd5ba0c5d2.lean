-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_FlagBundles_continuousOn_zonalKernel_mul_eval_42fd5ba0c5d2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T17:41:11.199399+00:00
-- url     : https://prove2.me/submissions/5e50ab36-f851-4294-9a55-5e42446a9f20

import Mathlib
import Definitions.hex_e4.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_Statements
import Definitions.hex_24.hex_44.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_ZonalPairingCalculus

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FlagBundles
open Polynomial MeasureTheory Set
noncomputable section
namespace GroundTheory.Heights₂.Heights.FlagBundles
theorem _root_.solution {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) (H : ℝ[X]) :
    ContinuousOn (fun y => zonalKernel x y * H.eval y) (Icc (-1) 1) := by
  apply ContinuousOn.mul _ H.continuous.continuousOn
  unfold zonalKernel
  apply ContinuousOn.mul continuousOn_const
  apply ContinuousOn.log (by fun_prop)
  intro y _
  have h1 : 0 < 1 + max x y := by linarith [le_max_left x y, hx.1]
  have h2 : 0 < 1 - min x y := by linarith [min_le_left x y, hx.2]
  exact (div_pos (mul_pos h1 h2) (by norm_num)).ne'
end GroundTheory.Heights₂.Heights.FlagBundles
