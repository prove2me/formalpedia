-- Prove2me | solution 1 for JwsCrit.processable_registered_irrelevant
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-18T23:40:17.5886+00:00
-- url     : https://prove2.me/submissions/9d842de5-8634-4ed4-a478-ba9c05aa9021

import Mathlib
import Definitions.hex_a8.hex_ec.Def_JwsCrit

namespace JwsCrit

theorem aux_main_processable_registered_irrelevant (sup : List String) (h : Header) (hwf : wellFormed h) :
    processable sup h ↔ processable (sup.filter (fun n => n ∉ registered)) h := by
  unfold processable
  constructor
  · intro hp hc n hn
    have h1 := hp hc n hn
    have h2 := ((hwf.2 hc).2.2 n hn).2
    simp [List.mem_filter, h1, h2]
  · intro hp hc n hn
    exact (List.mem_filter.mp (hp hc n hn)).1

end JwsCrit

open JwsCrit

theorem solution (sup : List String) (h : Header) (hwf : wellFormed h) :
    processable sup h ↔ processable (sup.filter (fun n => n ∉ registered)) h :=
  JwsCrit.aux_main_processable_registered_irrelevant sup h hwf
