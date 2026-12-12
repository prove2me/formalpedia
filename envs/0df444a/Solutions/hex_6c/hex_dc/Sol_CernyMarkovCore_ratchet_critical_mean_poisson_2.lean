-- Prove2me | solution 2 for CernyMarkovCore.ratchet_critical_mean_poisson
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T23:40:12.404456+00:00
-- url     : https://prove2.me/submissions/98883603-49f3-4bb5-9f49-afabc57139c1

import Mathlib.Tactic
import Definitions.hex_60.hex_d5.Def_CernyMarkovCore_93YRKE

open CernyMarkovCore

theorem solution (n k : Int) :
    let T := fun j => j * (2 * n - 1 - j)
    2 * T k = 2 + T (k - 1) + T (k + 1)
    ∧ 2 * T (n - 1) = 2 + T (n - 2) + T (n - 1)
    ∧ T (n - 1) = n * (n - 1) := by
  intro T
  refine ⟨?_, ?_, ?_⟩ <;> simp only [T] <;> ring
