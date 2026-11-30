-- Prove2me | solution 1 for GlobalTheory.SizeNum.aOf_ge
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T04:17:08.792613+00:00
-- url     : https://prove2.me/submissions/af5505a9-0d2e-440b-92e0-4a9060ae334c

import Mathlib
import Definitions.hex_c2.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_OnePlaceKF
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_83.hex_ba.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LeadMinorK
import Definitions.hex_97.hex_af.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_DegVand
import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
import Definitions.hex_79.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MomentPieriNumericsOfSizeHyps
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open BranchingSupport GlobalTheory.CellAmp GlobalTheory.Amp Formalism.BasicNotions Formalism.MainNotions.S Formalism.QuantumDeterminants Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
namespace GlobalTheory.SizeNum
private lemma sqrt_two_mul_succ_le (r : ℕ) (n : ℝ) (hn : 2 * ((r : ℝ) + 1) ≤ n) :
    Real.sqrt (2 * ((r : ℝ) + 1)) ≤ n := by
  have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  calc Real.sqrt (2 * ((r : ℝ) + 1)) ≤ Real.sqrt (n ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
    _ = n := Real.sqrt_sq (by linarith)
end GlobalTheory.SizeNum
end

set_option autoImplicit false
open BranchingSupport GlobalTheory.CellAmp GlobalTheory.Amp Formalism.BasicNotions Formalism.MainNotions.S Formalism.QuantumDeterminants Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.SizeNum
namespace GlobalTheory.SizeNum
theorem _root_.solution (r : ℕ) (n h : ℝ) (hn : 2 * ((r : ℝ) + 1) ≤ n) (hh : n ^ 19 / 4 ≤ h) :
    n ^ 18 / 32 ≤ Formalism.FourierDecayAlt.ThreeDimData.aOf r h := by
  have hs := sqrt_two_mul_succ_le r n hn
  have hr : (0 : ℝ) < 2 * ((r : ℝ) + 1) := by positivity
  have hsp : 0 < Real.sqrt (2 * ((r : ℝ) + 1)) := Real.sqrt_pos.mpr hr
  have hn0 : 0 ≤ n := by linarith
  unfold Formalism.FourierDecayAlt.ThreeDimData.aOf
  rw [le_div_iff₀ (by positivity)]
  calc n ^ 18 / 32 * (8 * Real.sqrt (2 * ((r : ℝ) + 1))) ≤ n ^ 18 / 32 * (8 * n) := by gcongr
    _ = n ^ 19 / 4 := by ring
    _ ≤ h := hh
end GlobalTheory.SizeNum
