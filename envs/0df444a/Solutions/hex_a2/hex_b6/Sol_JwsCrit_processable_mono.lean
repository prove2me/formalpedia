-- Prove2me | solution 1 for JwsCrit.processable_mono
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-18T23:36:39.306717+00:00
-- url     : https://prove2.me/submissions/e3b9f011-b902-4be9-b720-43c7248d8b3e

import Mathlib
import Definitions.hex_a8.hex_ec.Def_JwsCrit

namespace JwsCrit

theorem aux_main_processable_mono (sup sup' : List String) (h : Header)
    (hsub : ∀ n, n ∈ sup → n ∈ sup') (hp : processable sup h) : processable sup' h := by
  intro hc n hn
  exact hsub n (hp hc n hn)

end JwsCrit

open JwsCrit

theorem solution (sup sup' : List String) (h : Header)
    (hsub : ∀ n, n ∈ sup → n ∈ sup') (hp : processable sup h) : processable sup' h :=
  JwsCrit.aux_main_processable_mono sup sup' h hsub hp
