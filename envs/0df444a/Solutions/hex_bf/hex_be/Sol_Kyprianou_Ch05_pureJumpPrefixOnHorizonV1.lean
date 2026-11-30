-- Prove2me | solution 1 for Kyprianou.Ch05.pureJumpPrefixOnHorizonV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T20:18:40.672155+00:00
-- url     : https://prove2.me/submissions/10e91918-0b7a-41c1-8131-8e6273e1b8f8

import Mathlib
open MeasureTheory ProbabilityTheory Filter Set Function Topology
open scoped NNReal ENNReal BigOperators
set_option autoImplicit false

/-- Represent a pure-jump path on a finite horizon by a single summable prefix family. -/
theorem solution
    (f : ℝ≥0 → ℝ) (T : ℝ≥0)
    (hf : ∀ t : ℝ≥0,
      Summable (fun s : Ioc (0 : ℝ≥0) t => |f s - leftLim f s|) ∧
      f t = ∑' s : Ioc (0 : ℝ≥0) t, (f s - leftLim f s)) :
    ∃ j : ℝ≥0 → ℝ, Summable (fun s => |j s|) ∧
      ∀ t ∈ Icc 0 T, f t = ∑' s, if s ≤ t then j s else 0 := by
  classical
  let j : ℝ≥0 → ℝ := fun s => (Ioc (0 : ℝ≥0) T).indicator
    (fun v => f v - leftLim f v) s
  have hj : Summable ((Ioc (0 : ℝ≥0) T).indicator
      (fun s => |f s - leftLim f s|)) :=
    summable_subtype_iff_indicator.mp (hf T).1
  refine ⟨j, ?_, ?_⟩
  · convert hj using 1
    funext s
    by_cases hs : s ∈ Ioc (0 : ℝ≥0) T <;> simp [j, hs]
  · intro t ht
    rw [(hf t).2]
    calc
      _ = ∑' s, (Ioc (0 : ℝ≥0) t).indicator (fun v => f v - leftLim f v) s :=
        tsum_subtype _ _
      _ = _ := ?_
    apply tsum_congr
    intro s
    by_cases hs : s ∈ Ioc (0 : ℝ≥0) t
    · have hT : s ∈ Ioc (0 : ℝ≥0) T := ⟨hs.1, hs.2.trans ht.2⟩
      simp [j, hs, hT, hs.2]
    · by_cases hst : s ≤ t
      · have hn : s ∉ Ioc (0 : ℝ≥0) T := fun hT => hs ⟨hT.1, hst⟩
        simp [j, hs, hn, hst]
      · simp [hs, hst]

