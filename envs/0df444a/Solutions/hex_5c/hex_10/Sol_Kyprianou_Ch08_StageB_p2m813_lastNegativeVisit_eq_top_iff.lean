-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.p2m813_lastNegativeVisit_eq_top_iff
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-05T07:45:24.903314+00:00
-- url     : https://prove2.me/submissions/0455bf71-e546-43d7-aca9-4be61a7095f5

import Definitions.hex_2c.hex_fc.Def_Kyprianou_Ch08_BorelRestartLaw
import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Theorems.hex_46.hex_cb.Thm_Kyprianou_Ch08_StageB_p2m812_last_negative_visit_le_iff

open MeasureTheory ProbabilityTheory Set Filter Topology
open Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal
set_option autoImplicit false

/-! **The unbounded side of the last exit.**

For a path `g : ℝ≥0 → ℝ`:

```
lastNegativeVisit (fun s (_ : Unit) => g s) () = (⊤ : WithTop ℝ≥0)
    ⟺  ∀ c : ℝ≥0, ∃ u : ℝ≥0, c < u ∧ g u < 0
```

**Why it matters.**  Round 12's primitive `p2m812_last_negative_visit_le_iff` characterises the
last exit from the *bounded* side: `lastNegativeVisit g ≤ c ↔ ∀ u, c < u → 0 ≤ g u`.  This
theorem is its other side, the *unbounded* one: the last exit is `⊤` exactly when the path is
strictly negative at arbitrarily large times.  Together the two say that the last exit reads the
sign of the path one time at a time, from either end.

**The proof.**  For the forward direction, if the last exit is `⊤` then it is not at most any
finite level, and the contrapositive of round 12's primitive turns that into the existence of a
negative time beyond every level.  For the backward direction, if the negative times are unbounded
then the set of negative times is not bounded above on `WithTop ℝ≥0`, and
`WithTop.sSup_of_not_bddAbove` gives the supremum as `⊤`.

**Why this is the bridge.**  The unbounded side is what the platform's own `G_delta` remark
about the top level set needs, and it is the exact statement the remark's proof turns on. -/

theorem solution (g : ℝ≥0 → ℝ) :
    lastNegativeVisit (fun s (_ : Unit) => g s) () = (⊤ : WithTop ℝ≥0) ↔
      ∀ c : ℝ≥0, ∃ u : ℝ≥0, c < u ∧ g u < 0 := by
  constructor
  · intro h c
    have hn : ¬ (lastNegativeVisit (fun s (_ : Unit) => g s) () ≤ (c : WithTop ℝ≥0)) := by
      rw [h]
      exact fun hc => (not_le_of_gt (WithTop.coe_lt_top (a := c))) hc
    have hex : ∃ u : ℝ≥0, c < u ∧ g u < 0 := by
      by_contra hcon
      have hall : ∀ u : ℝ≥0, c < u → 0 ≤ g u := by
        intro u hu
        by_contra hc
        have hneg : g u < 0 := lt_of_not_ge hc
        exact hcon ⟨u, hu, hneg⟩
      exact hn ((p2m812_last_negative_visit_le_iff g c).mpr hall)
    exact hex
  · intro h
    set S : Set (WithTop ℝ≥0) :=
      {t : WithTop ℝ≥0 | ∃ u : ℝ≥0, 0 < u ∧ (u : WithTop ℝ≥0) = t ∧ g u < 0} with hSdef
    have hnotbdd : ¬ BddAbove (((fun a : ℝ≥0 => (a : WithTop ℝ≥0)) ⁻¹' S : Set ℝ≥0)) := by
      intro hb
      obtain ⟨a, ha⟩ := hb
      obtain ⟨u, hu, hneg⟩ := h a
      have hu0 : (0 : ℝ≥0) < u := lt_of_le_of_lt (bot_le : (0 : ℝ≥0) ≤ a) hu
      have hmem : u ∈ ((fun a : ℝ≥0 => (a : WithTop ℝ≥0)) ⁻¹' S : Set ℝ≥0) := by
        refine mem_preimage.mpr ?_
        rw [hSdef, Set.mem_ofPred_eq]
        exact ⟨u, hu0, rfl, hneg⟩
      have hle : u ≤ a := ha hmem
      exact absurd hle (not_le_of_gt hu)
    have hS : sSup S = lastNegativeVisit (fun s (_ : Unit) => g s) () := by rfl
    rw [← hS]
    exact WithTop.sSup_of_not_bddAbove hnotbdd
