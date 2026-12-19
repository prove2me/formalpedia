-- Prove2me | solution 1 for JwsCrit.unlisted_ignored
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-18T23:37:22.495944+00:00
-- url     : https://prove2.me/submissions/693766eb-c857-47fa-aeac-b58e04d3dd73

import Mathlib
import Definitions.hex_a8.hex_ec.Def_JwsCrit

namespace JwsCrit

theorem aux_main_unlisted_ignored (sup : List String) (h : Header) (m : String) (hm : m ≠ "crit") :
    processable sup ⟨m :: h.names, h.critValue⟩ ↔ processable sup h := by
  unfold processable
  simp [List.mem_cons, Ne.symm hm]

end JwsCrit

open JwsCrit

theorem solution (sup : List String) (h : Header) (m : String) (hm : m ≠ "crit") :
    processable sup ⟨m :: h.names, h.critValue⟩ ↔ processable sup h :=
  JwsCrit.aux_main_unlisted_ignored sup h m hm
