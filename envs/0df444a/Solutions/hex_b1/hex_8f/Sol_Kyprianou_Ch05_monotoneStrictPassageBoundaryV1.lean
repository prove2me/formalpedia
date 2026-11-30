-- Prove2me | solution 1 for Kyprianou.Ch05.monotoneStrictPassageBoundaryV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T16:43:21.738048+00:00
-- url     : https://prove2.me/submissions/43e41f00-6eb6-4b66-b12b-e5cdc8dd9cc2

import Theorems.hex_27.hex_0a.Thm_Kyprianou_Ch05_monotoneStrictPassageClockBoundsV1
import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_44.hex_14.Def_Kyprianou_Ch03_CompletedNaturalFiltration
open MeasureTheory Set Filter ProbabilityTheory Topology Kyprianou.Ch05
open scoped ENNReal NNReal Topology Classical
set_option autoImplicit false
/-- At a finite strict passage, right continuity gives the post-passage value at least the barrier. All earlier values lie below the barrier, so the left limit belongs to the interval from zero to the barrier. -/
theorem solution
    (f : NNReal → ℝ) (hm : Monotone f) (hz : f 0 = 0)
    (hr : ∀ t : NNReal, ContinuousWithinAt f (Ici t) t)
    (x : ℝ) (hx : 0 < x) (T : ENNReal)
    (hT : T = sInf ((fun t : NNReal => (t : ENNReal)) ''
      {t : NNReal | 0 < t ∧ x < f t})) (hfin : T ≠ ⊤) :
    0 < T.toNNReal ∧ x ≤ f T.toNNReal ∧
      Function.leftLim f T.toNNReal ∈ Icc 0 x := by
  let t := T.toNNReal
  have ht : (t : ENNReal) = T := ENNReal.coe_toNNReal hfin
  have hpost : x ≤ f t := by
    have hlim := (hr t).mono (Ioi_subset_Ici_self : Ioi t ⊆ Ici t)
    apply ge_of_tendsto hlim
    filter_upwards [self_mem_nhdsWithin (a := t) (s := Ioi t)] with s hs
    have hts : T < (s : ENNReal) := by
      rw [← ht,ENNReal.coe_lt_coe]
      exact hs
    exact ((monotoneStrictPassageClockBoundsV1 f hm x T hT s).1 hts).le
  have htpos : 0 < t := by
    by_contra! h
    have he : t = 0 := le_antisymm h bot_le
    rw [he,hz] at hpost
    exact (not_le_of_gt hx) hpost
  have hleft : Function.leftLim f t ≤ x := by
    letI : (nhdsWithin t (Iio t)).NeBot := nhdsLT_neBot_of_exists_lt ⟨0,htpos⟩
    apply le_of_tendsto (hm.tendsto_leftLim t)
    filter_upwards [self_mem_nhdsWithin (a := t) (s := Iio t)] with s hs
    by_contra! h
    have hspos : 0 < s := by
      by_contra! hs0
      have he : s = 0 := le_antisymm hs0 bot_le
      rw [he,hz] at h
      exact (not_lt_of_ge hx.le) h
    have hb := (monotoneStrictPassageClockBoundsV1 f hm x T hT s).2 hspos h
    rw [← ht,ENNReal.coe_le_coe] at hb
    exact (not_le_of_gt hs) hb
  exact ⟨htpos,hpost,⟨by rw [← hz]; exact hm.le_leftLim htpos,hleft⟩⟩

