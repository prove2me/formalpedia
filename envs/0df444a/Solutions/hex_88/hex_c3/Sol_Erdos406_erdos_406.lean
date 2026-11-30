-- Prove2me | solution 1 for Erdos406.erdos_406
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @nirsi_math
-- created : 2026-11-28T13:31:10.82959+00:00
-- url     : https://prove2.me/submissions/ce33dca1-4d17-438a-968c-1f5fac81947b
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_a6.hex_7b.Def_Erdos406Runs
import Theorems.hex_b5.hex_7d.Thm_Erdos406_runs_bounded
import Theorems.hex_0f.hex_a6.Thm_Erdos406_runs_finite

/-- Erdős Problem 406 reduces to two inputs: a uniform bound on the number of
maximal blocks of `1`s in the ternary expansion of an exceptional power of two,
and the finiteness, for each fixed number of blocks, of the set of exceptional
powers of two with that many blocks. -/
theorem solution :
    { n : ℕ | n.isPowerOfTwo ∧ Nat.digits 3 n ⊆ [0, 1] }.Finite := by
  obtain ⟨R, hR⟩ := Erdos406.runs_bounded
  refine Set.Finite.subset (Erdos406.runs_finite R) ?_
  intro n hn
  exact ⟨hn.1, hn.2, hR n hn.1 hn.2⟩
