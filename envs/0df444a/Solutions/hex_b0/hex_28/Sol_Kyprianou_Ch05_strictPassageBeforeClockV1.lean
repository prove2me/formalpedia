-- Prove2me | solution 1 for Kyprianou.Ch05.strictPassageBeforeClockV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T17:09:22.111167+00:00
-- url     : https://prove2.me/submissions/2b1b60ef-b767-4bfd-8f86-ce00c6a13db6

import Theorems.hex_10.hex_ef.Thm_Kyprianou_Ch05_strictMonoHitClockV1
import Theorems.hex_27.hex_0a.Thm_Kyprianou_Ch05_monotoneStrictPassageClockBoundsV1
import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Filter ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false
open Set Topology Kyprianou.Ch05
open scoped Classical Topology
/-- Strict monotonicity and the exact-hit clock lemma imply that every time strictly before the strict passage clock has value strictly below the barrier. -/
theorem solution
    (f : NNReal → ℝ) (hf : StrictMono f) (hz : f 0 = 0)
    (x : ℝ) (hx : 0 < x) (T : ENNReal)
    (hT : T = sInf ((fun t : NNReal => (t : ENNReal)) '' {t : NNReal | 0 < t ∧ x < f t}))
    (s : NNReal) (hs : (s : ENNReal) < T) : f s < x := by
  by_contra! hh
  rcases eq_or_lt_of_le hh with he|he
  · have ht := strictMonoHitClockV1 f hf s x he.symm
    rw [← hT] at ht
    exact (ne_of_lt hs) ht.symm
  · have hpos : 0 < s := by
      by_contra! hs0
      have he' : s = 0 := le_antisymm hs0 bot_le
      rw [he',hz] at he
      exact (not_lt_of_ge hx.le) he
    exact (not_le_of_gt hs) ((monotoneStrictPassageClockBoundsV1 f hf.monotone x T hT s).2 hpos he)
