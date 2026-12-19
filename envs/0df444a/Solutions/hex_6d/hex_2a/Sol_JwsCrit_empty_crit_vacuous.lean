-- Prove2me | solution 1 for JwsCrit.empty_crit_vacuous
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-18T23:38:49.599787+00:00
-- url     : https://prove2.me/submissions/bc9ec834-0d44-4c70-b048-4a75c9c6ff9d

import Mathlib
import Definitions.hex_a8.hex_ec.Def_JwsCrit

namespace JwsCrit

theorem aux_main_empty_crit_vacuous (sup : List String) (h : Header) (hempty : h.critValue = []) : processable sup h := by
  intro _ n hn
  rw [hempty] at hn
  simp at hn

end JwsCrit

open JwsCrit

theorem solution (sup : List String) (h : Header) (hempty : h.critValue = []) : processable sup h :=
  JwsCrit.aux_main_empty_crit_vacuous sup h hempty
