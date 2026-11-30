-- Prove2me | solution 1 for Formalism.MainNotions.N.FrobeniusPowerSeries.cW_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T11:00:10.470306+00:00
-- url     : https://prove2.me/submissions/c0ab99bb-f696-426f-b0e5-0ce6d3a29c1a

import Mathlib
import Definitions.hex_7c.hex_c6.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_InvSubOneSqLeInv
import Definitions.hex_ef.hex_6b.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_TsumThree

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.FrobeniusPowerSeries
namespace Formalism.MainNotions.N.FrobeniusPowerSeries
theorem _root_.solution (l : ℕ) (hl : 11 ≤ l) (h η H : ℕ) (hη : η + 1 ≤ h) (hH : H ≤ h + η) :
    (cW l H : ℝ) ≤ 2 + Real.logb l (2 * (h : ℝ)) := by
  have hL : (1:ℝ) < l := by
    have : (11:ℝ) ≤ l := by exact_mod_cast hl
    linarith
  have hH1 : (H:ℝ) + 1 ≤ 2 * (h:ℝ) := by
    have : H + 1 ≤ 2 * h := by omega
    exact_mod_cast this
  have hpos : (0:ℝ) < (H:ℝ) + 1 := by positivity
  have hlog0 : 0 ≤ Real.logb l ((H:ℝ) + 1) :=
    Real.logb_nonneg hL (by linarith [(Nat.cast_nonneg H : (0:ℝ) ≤ H)])
  have hmono : Real.logb l ((H:ℝ) + 1) ≤ Real.logb l (2 * (h:ℝ)) := by
    first
      | exact Real.logb_le_logb_of_le hL hpos hH1
      | exact (Real.logb_le_logb hL hpos (by linarith)).mpr hH1
  have hc := Nat.ceil_lt_add_one (show (0:ℝ) ≤ 1 + Real.logb l ((H:ℝ) + 1) by linarith)
  unfold cW
  linarith
end Formalism.MainNotions.N.FrobeniusPowerSeries
