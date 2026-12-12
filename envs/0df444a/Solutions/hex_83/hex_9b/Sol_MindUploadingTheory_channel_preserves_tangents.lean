-- Prove2me | solution 1 for MindUploadingTheory.channel_preserves_tangents
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T18:12:51.790505+00:00
-- url     : https://prove2.me/submissions/e73e6c46-afb3-4e5d-8ddb-04c8c5bb7e0e

import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Definitions.hex_45.hex_9c.Def_MUT_FiniteLaws

open MindUploadingTheory
open scoped BigOperators

theorem solution {X Y : Type} [Fintype X] [Fintype Y]
    (v : X → ℝ) (K : X → Y → ℝ)
    (hK : ∀ x, IsFiniteLaw (K x)) (hv : ∑ x, v x = 0) :
    ∑ y, finiteChannelOutput v K y = 0 := by
  unfold finiteChannelOutput
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, fun x => (hK x).2, mul_one]
  exact hv
