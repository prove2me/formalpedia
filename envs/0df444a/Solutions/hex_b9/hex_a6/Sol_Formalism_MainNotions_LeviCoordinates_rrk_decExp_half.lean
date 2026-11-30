-- Prove2me | solution 1 for Formalism.MainNotions.LeviCoordinates.rrk_decExp_half
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T21:18:10.044847+00:00
-- url     : https://prove2.me/submissions/59fc4f31-5460-4521-912a-8132e29211db

import Definitions.hex_48.hex_b7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_KernelDiagonalOfDecayThreshold
import Definitions.hex_56.hex_b4.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_KernelDiagonalOfTriangleInequality

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LeviCoordinates
open MeasureTheory NumberField Set TopologicalSpace
open scoped InnerProductSpace ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData Formalism.MainNotions.BridgeLemma
open Formalism.HermitianLatticeCounting.S7 (decExp)
namespace Formalism.MainNotions.LeviCoordinates
theorem _root_.solution {h : ℝ} (hh : 0 ≤ h) (q : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    2 * decExp (h / 8) q u ≤ decExp h q (u / 2) := by
  unfold decExp
  have hc : 0 ≤ Real.sqrt (2 * (q : ℝ)) := Real.sqrt_nonneg _
  have hm : min (u ^ 2) (u / Real.sqrt (2 * (q : ℝ))) ≤
      4 * min ((u / 2) ^ 2) (u / 2 / Real.sqrt (2 * (q : ℝ))) := by
    rw [mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 4)]
    apply min_le_min
    · exact le_of_eq (by ring)
    · have h0 : 0 ≤ u / Real.sqrt (2 * (q : ℝ)) := div_nonneg hu hc
      rw [show 4 * (u / 2 / Real.sqrt (2 * (q : ℝ))) = 2 * (u / Real.sqrt (2 * (q : ℝ))) by ring]
      linarith
  have hm1 : 0 ≤ min (u ^ 2) (u / Real.sqrt (2 * (q : ℝ))) := le_min (sq_nonneg u) (div_nonneg hu hc)
  nlinarith [mul_le_mul_of_nonneg_left hm hh]
end Formalism.MainNotions.LeviCoordinates
