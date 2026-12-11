-- Prove2me | solution 1 for WeakTree3.tree3_exact
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @loader3229
-- created : 2026-12-11T13:20:16.21804+00:00
-- url     : https://prove2.me/submissions/79594b51-f16f-46ea-8eb3-04c8c85d2a0c
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_23.hex_7d.Def_WeakTree3_definitions
import Theorems.hex_00.hex_86.Thm_WeakTree3_giroux_lower_bound
import Theorems.hex_6c.hex_80.Thm_WeakTree3_global_upper_bound

/-!
Decompose the goal `WeakTree3.tree3_exact : Tree3Target` into its two halves.

`Tree3Target` is `ExactLength (3*2^48-8)`, the conjunction of
  (1) existence of a bounded bad sequence of that length (the lower bound), and
  (2) the claim that no bounded bad sequence is longer (the upper bound).

Each half is exactly one milestone theorem on the platform, so the goal follows
by assembling them. This submission introduces no new axioms or sorry; the two
imported child theorems are used as proof terms.
-/

open WeakTree3

theorem solution : WeakTree3.Tree3Target := by
  constructor
  · exact WeakTree3.giroux_lower_bound
  · exact WeakTree3.global_upper_bound
