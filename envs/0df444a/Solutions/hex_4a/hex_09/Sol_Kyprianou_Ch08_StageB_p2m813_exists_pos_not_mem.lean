-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.p2m813_exists_pos_not_mem
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-05T07:45:24.786715+00:00
-- url     : https://prove2.me/submissions/30d963d7-3e61-4994-9d4c-90c9d296c539

import Definitions.hex_2c.hex_fc.Def_Kyprianou_Ch08_BorelRestartLaw
import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A

open MeasureTheory ProbabilityTheory Set Filter Topology Function
open Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal
set_option autoImplicit false

/-! **The cardinality engine, published.**

For a countable set of times `C : Set ℝ≥0` there is a positive time `u` with `u ∉ C`:

```
∃ u : ℝ≥0, 0 < u ∧ u ∉ C
```

**Why it matters.**  This is the fact every diagonal argument in this mission needs: to move a
functional without touching countably many coordinates, one must first find a coordinate the
countable set does not see.  In round 12 it was a *private* lemma inside the target theorem
`p2m812_last_exit_not_countably_determined`; a private lemma cannot be imported, so the diagonal
could never be reused.  Publishing it turns one proof into a reusable engine, and it is the first
thing any later diagonal should cite.

**The proof.**  `ℝ≥0` is uncountable, because `Real.toNNReal ∘ Real.exp` is injective, so its
positive half-line cannot be contained in a countable `C`. -/

lemma not_countable_Ioi_nnreal : ¬ (Set.Ioi (0 : ℝ≥0) : Set ℝ≥0).Countable := by
  intro h
  have hg : Function.Injective (fun r : ℝ => Real.toNNReal (Real.exp r)) := by
    intro a b hab
    have h1 : Real.exp a = Real.exp b := by
      have hab' : (Real.exp a).toNNReal = (Real.exp b).toNNReal := hab
      rw [Real.toNNReal_of_nonneg (Real.exp_pos a).le,
          Real.toNNReal_of_nonneg (Real.exp_pos b).le] at hab'
      have h3 := congrArg Subtype.val hab'
      exact h3
    exact Real.exp_strictMono.injective h1
  have hsub : (fun r : ℝ => Real.toNNReal (Real.exp r)) '' (Set.univ : Set ℝ)
      ⊆ Set.Ioi (0 : ℝ≥0) := by
    intro u hu
    obtain ⟨r, hr, hu'⟩ := hu
    subst hu'
    refine Set.mem_Ioi.mpr ?_
    have h1 : ((0 : ℝ≥0) : ℝ) < (Real.toNNReal (Real.exp r) : ℝ) := by
      rw [Real.coe_toNNReal (Real.exp r) (Real.exp_pos r).le]
      exact Real.exp_pos r
    exact NNReal.coe_lt_coe.mp h1
  have himg : ((fun r : ℝ => Real.toNNReal (Real.exp r)) '' (Set.univ : Set ℝ)).Countable :=
    h.mono hsub
  have hcnt : (Set.univ : Set ℝ).Countable :=
    countable_of_injective_of_countable_image hg.injOn himg
  exact Set.not_countable_univ hcnt

theorem solution (C : Set ℝ≥0) (hC : C.Countable) :
    ∃ u : ℝ≥0, 0 < u ∧ u ∉ C := by
  by_contra h
  have h' : ∀ u : ℝ≥0, 0 < u → u ∈ C := by
    intro u hu
    by_contra hc
    exact h ⟨u, hu, hc⟩
  have hc : (Set.Ioi (0 : ℝ≥0) : Set ℝ≥0).Countable :=
    Countable.mono (fun u hu => h' u (Set.mem_Ioi.mp hu)) hC
  exact not_countable_Ioi_nnreal hc
