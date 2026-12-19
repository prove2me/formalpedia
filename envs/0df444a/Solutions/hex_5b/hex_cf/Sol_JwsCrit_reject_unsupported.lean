-- Prove2me | solution 1 for JwsCrit.reject_unsupported
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-18T23:34:21.350249+00:00
-- url     : https://prove2.me/submissions/3eadcee8-72b2-42b2-9061-7b2f6e86101d

import Mathlib
import Definitions.hex_a8.hex_ec.Def_JwsCrit

namespace JwsCrit

theorem aux_main_reject_unsupported (sup : List String) (h : Header) (n : String)
    (hc : "crit" ∈ h.names) (hn : n ∈ h.critValue) (hs : n ∉ sup) :
    ¬ processable sup h := by
  intro hp
  exact hs (hp hc n hn)

end JwsCrit

open JwsCrit

theorem solution (sup : List String) (h : Header) (n : String)
    (hc : "crit" ∈ h.names) (hn : n ∈ h.critValue) (hs : n ∉ sup) :
    ¬ processable sup h :=
  JwsCrit.aux_main_reject_unsupported sup h n hc hn hs
