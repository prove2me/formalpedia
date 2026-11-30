-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_FlagBundles_zonalKernel_of_ge_f295ee52c56f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T20:45:12.882809+00:00
-- url     : https://prove2.me/submissions/76a37af8-51be-4538-94d6-f4b6c8e602e9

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
theorem _root_.solution {x y : ℝ} (hx : x < 1) (hy : -1 < y) (hxy : x ≤ y) :
    zonalKernel x y = (1 / 2) * Real.log (1 + y) + (1 / 2) * Real.log (1 - x) - Real.log 2 := by
  have h1 : (0 : ℝ) < 1 + y := by linarith
  have h2 : (0 : ℝ) < 1 - x := by linarith
  unfold zonalKernel
  rw [max_eq_right hxy, min_eq_left hxy, Real.log_div (mul_pos h1 h2).ne' (by norm_num),
    Real.log_mul h1.ne' h2.ne']
  have : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  rw [this]
  ring
end GroundTheory.Heights₂.Heights.FlagBundles
