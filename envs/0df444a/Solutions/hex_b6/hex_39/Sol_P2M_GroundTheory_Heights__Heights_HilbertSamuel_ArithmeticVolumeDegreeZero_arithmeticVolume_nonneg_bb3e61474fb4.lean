-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_ArithmeticVolumeDegreeZero_arithmeticVolume_nonneg_bb3e61474fb4
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T11:58:00.481358+00:00
-- url     : https://prove2.me/submissions/e3db9a57-4ae4-403a-826e-18cdca0455ea

import Mathlib
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
import Definitions.hex_04.hex_28.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_IsSemipositiveRelTrivLine
import Definitions.hex_c1.hex_29.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsShiftIntersectionPolynomial
import Definitions.hex_a2.hex_5b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsShiftDegreePolynomial
import Definitions.hex_04.hex_b5.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsShiftNefBig
import Definitions.hex_5c.hex_ca.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsShiftVolumeBound
import Definitions.hex_8e.hex_d6.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsAntisym
import Definitions.hex_96.hex_69.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_CoeffLeOfEvalLeMul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.GeometryOfNumbersTheory Filter
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.ArithmeticVolumeDegreeZero
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.ArithmeticVolumeDegreeZero
theorem _root_.solution {Ω : Type*} [CommRing Ω] (P : ℕ → Ω → Prop) (La : ℕ → AddSubgroup Ω) (a D : ℕ) :
    0 ≤ arVolP P La a D := by
  unfold arVolP
  have hu : ∀ k : ℕ, 0 ≤ smallSectionCount P La (a * k) / (((a * k : ℕ) : ℝ) ^ (D + 1) / ((D + 1).factorial : ℝ)) :=
    fun k => div_nonneg (Real.log_natCast_nonneg _) (by positivity)
  by_cases hb : IsBoundedUnder (· ≤ ·) atTop
      (fun k : ℕ => smallSectionCount P La (a * k) / (((a * k : ℕ) : ℝ) ^ (D + 1) / ((D + 1).factorial : ℝ)))
  · exact le_limsup_of_frequently_le (Frequently.of_forall hu) hb
  · rw [Real.limsup_of_not_isBoundedUnder hb]
end GroundTheory.Heights₂.Heights.HilbertSamuel.ArithmeticVolumeDegreeZero
