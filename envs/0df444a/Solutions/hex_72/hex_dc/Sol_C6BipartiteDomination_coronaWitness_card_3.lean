-- Prove2me | solution 3 for C6BipartiteDomination.coronaWitness_card
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:14:28.059637+00:00
-- url     : https://prove2.me/submissions/75d7425a-ccd0-47a0-95ef-c1dfdc82deb3

import Definitions.hex_df.hex_80.Def_C6BipartiteDomination_Basic
import Mathlib.Tactic.FinCases
import Definitions.hex_ff.hex_04.Def_C6BipartiteDomination_Corona
set_option autoImplicit true
open C6BipartiteDomination
theorem solution : coronaWitness.card = 8 := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold coronaWitness.card; first | rfl | omega | ring | norm_num | simp_all | grind)
