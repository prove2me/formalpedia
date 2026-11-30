-- Prove2me | solution 1 for GlobalTheory.lintegral_Ioi_mul_eq_lintegral_Ioi_sqrt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T13:18:05.823593+00:00
-- url     : https://prove2.me/submissions/6470eab8-aac4-4da7-9504-2eaa545cbd52

import Mathlib
import Definitions.hex_a9.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ImageSqIoi
import Definitions.hex_42.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LintegralComplexEqLintegralSqrtMulExp
import Theorems.hex_41.hex_37.Thm_GlobalTheory_SquareImageInterval_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution (G : ℝ → ENNReal) :
    ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal r * G r
      = ∫⁻ u in Set.Ioi (0 : ℝ), (2 : ENNReal)⁻¹ * G (Real.sqrt u) := by
  first
  | exact @_root_.GlobalTheory.SquareImageInterval.main
  | exact _root_.GlobalTheory.SquareImageInterval.main
  | (apply _root_.GlobalTheory.SquareImageInterval.main <;> assumption)
  | (intros; apply _root_.GlobalTheory.SquareImageInterval.main <;> assumption)
  | (intros; apply @_root_.GlobalTheory.SquareImageInterval.main <;> first | assumption | infer_instance)
  | (intros; exact _root_.GlobalTheory.SquareImageInterval.main ..)
end GlobalTheory
