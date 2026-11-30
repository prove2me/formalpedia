-- Prove2me | solution 1 for Formalism.MainNotions.LeviCoordinates.rrk_amgm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T21:18:06.969618+00:00
-- url     : https://prove2.me/submissions/46540474-ab2b-4297-8d6c-07299c0282ee

import Definitions.hex_48.hex_b7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_KernelDiagonalOfDecayThreshold
import Definitions.hex_56.hex_b4.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_KernelDiagonalOfTriangleInequality
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2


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
theorem _root_.solution {a b k P Q W : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hk : 0 ≤ k) (hW : 0 ≤ W) (hP : 0 ≤ P) (haP : a ≤ k * P)
    (hbQ : b ≤ k * Q) (hPQ : P * Q ≤ W ^ 2) : a * b ≤ k * W * ((a + b) / 2) := by
  have hab : 0 ≤ a * b := mul_nonneg ha hb
  have h1 : a * b ≤ (k * W) ^ 2 := by
    calc a * b ≤ (k * P) * (k * Q) := mul_le_mul haP hbQ hb (mul_nonneg hk hP)
      _ = k ^ 2 * (P * Q) := by ring
      _ ≤ k ^ 2 * W ^ 2 := mul_le_mul_of_nonneg_left hPQ (sq_nonneg k)
      _ = (k * W) ^ 2 := by ring
  have h2 : Real.sqrt (a * b) ≤ k * W := by
    calc Real.sqrt (a * b) ≤ Real.sqrt ((k * W) ^ 2) := Real.sqrt_le_sqrt h1
      _ = k * W := Real.sqrt_sq (mul_nonneg hk hW)
  have h3 : Real.sqrt (a * b) ≤ (a + b) / 2 := by
    have h4 : a * b ≤ ((a + b) / 2) ^ 2 := by nlinarith [sq_nonneg (a - b)]
    calc Real.sqrt (a * b) ≤ Real.sqrt (((a + b) / 2) ^ 2) := Real.sqrt_le_sqrt h4
      _ = (a + b) / 2 := Real.sqrt_sq (by linarith)
  calc a * b = Real.sqrt (a * b) * Real.sqrt (a * b) := (Real.mul_self_sqrt hab).symm
    _ ≤ k * W * ((a + b) / 2) := mul_le_mul h2 h3 (Real.sqrt_nonneg _) (mul_nonneg hk hW)
end Formalism.MainNotions.LeviCoordinates
