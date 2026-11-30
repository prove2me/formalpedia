-- Prove2me | solution 1 for Formalism.MainNotions.PlaneGram.br_exp_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T21:38:58.444073+00:00
-- url     : https://prove2.me/submissions/4e9ec388-7d01-4235-8fcb-1343537ffa5f

import Definitions.hex_01.hex_00.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_BrBase
import Definitions.hex_86.hex_6a.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_SecondValuationOfAdmitted

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.PlaneGram
open Formalism.MainNotions.G
namespace Formalism.MainNotions.PlaneGram
theorem _root_.solution {p : ℕ} (hp : 2 ≤ p) {r : ℕ} (hr : 1 ≤ r) (a b : ℕ) (hab : a ≤ b) :
    ((r.choose 2 : ℕ) : ℝ) * Real.logb p (2 * (a : ℝ) + r) + 1 ≤ (r : ℝ) ^ 2 * lg p r (2 * b) := by
  unfold lg
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have hpos : (0 : ℝ) < 2 * (a : ℝ) + r := by linarith
  have hlog0 : 0 ≤ Real.logb p (2 * (a : ℝ) + r) := Real.logb_nonneg hp1 (by linarith)
  have hmono : Real.logb p (2 * (a : ℝ) + r) ≤ Real.logb p (((2 * b : ℕ) : ℝ) + r) := by
    apply Real.logb_le_logb_of_le hp1 hpos
    push_cast
    have : (a : ℝ) ≤ b := by exact_mod_cast hab
    linarith
  have hch : ((r.choose 2 : ℕ) : ℝ) ≤ (r : ℝ) ^ 2 := by
    have : r.choose 2 ≤ r ^ 2 := Nat.choose_le_pow r 2
    exact_mod_cast this
  have hr2 : (1 : ℝ) ≤ (r : ℝ) ^ 2 := by nlinarith
  have hprod := mul_le_mul hch hmono hlog0 (by positivity)
  nlinarith
end Formalism.MainNotions.PlaneGram
