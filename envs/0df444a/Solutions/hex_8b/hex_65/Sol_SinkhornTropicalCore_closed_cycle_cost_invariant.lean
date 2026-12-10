-- Prove2me | solution 1 for SinkhornTropicalCore.closed_cycle_cost_invariant
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T19:08:29.727354+00:00
-- url     : https://prove2.me/submissions/3fad312c-894a-4808-9679-f083ca948272

import Definitions.hex_35.hex_ce.Def_SinkhornTropicalCore_91CR4Z
import Theorems.hex_48.hex_e0.Thm_SinkhornTropicalCore_getLast_cons_append_singleton
import Theorems.hex_36.hex_a2.Thm_SinkhornTropicalCore_walk_reduced_cost_telescopes

open SinkhornTropicalCore

theorem solution {n : Nat} (C : Fin n → Fin n → Int)
    (f : Fin n → Int) (u : Fin n) (mid : List (Fin n)) :
    walkCost (fun a b => reducedCost C f a b) (u :: (mid ++ [u])) =
    walkCost C (u :: (mid ++ [u])) := by
  have h := walk_reduced_cost_telescopes C f u (mid ++ [u])
  rw [getLast_cons_append_singleton mid u u] at h
  omega
