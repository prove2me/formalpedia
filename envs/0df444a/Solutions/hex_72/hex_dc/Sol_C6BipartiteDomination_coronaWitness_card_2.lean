-- Prove2me | solution 2 for C6BipartiteDomination.coronaWitness_card
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:09:11.680203+00:00
-- url     : https://prove2.me/submissions/a3bc23d4-b997-478c-9a15-3072a74238bb

import Definitions.hex_df.hex_80.Def_C6BipartiteDomination_Basic
import Mathlib.Tactic.FinCases
import Definitions.hex_ff.hex_04.Def_C6BipartiteDomination_Corona
set_option autoImplicit true
open C6BipartiteDomination
theorem solution : coronaWitness.card = 8 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
