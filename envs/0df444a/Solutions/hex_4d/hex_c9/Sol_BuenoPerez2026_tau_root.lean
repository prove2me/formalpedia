-- Prove2me | solution 1 for BuenoPerez2026.tau_root
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-14T02:04:11.787915+00:00
-- url     : https://prove2.me/submissions/5f131555-eca8-49c2-ad62-eee41fa72e74

import Mathlib
import Definitions.hex_ae.hex_11.Def_BuenoPerez2026_Defs

open BuenoPerez2026 Matrix
open scoped BigOperators

private theorem tau_root_core (n : ℕ) :
    tau n ^ 2 - n * tau n + n - 2 = 0 := by
  have hs0 : 0 ≤ ((n : ℝ) - 2) ^ 2 + 4 := by positivity
  have hs := Real.sq_sqrt hs0
  unfold tau
  nlinarith

theorem solution (n : ℕ) : tau n ^ 2 - n * tau n + n - 2 = 0 :=
  tau_root_core n
