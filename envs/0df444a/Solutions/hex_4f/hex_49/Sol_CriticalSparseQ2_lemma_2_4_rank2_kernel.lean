-- Prove2me | solution 1 for CriticalSparseQ2.lemma_2_4_rank2_kernel
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-09T15:31:40.031284+00:00
-- url     : https://prove2.me/submissions/2e0f8865-1069-4e81-8240-9efce2a96ce3

import Definitions.hex_46.hex_96.Def_CriticalSparseQ2Core_8PXTTR
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

open CriticalSparseQ2

theorem solution (g1 g2 g3 w1 w2 w3 r1 r2 r3 γ1 γ2 γ3 : Int)
    (h1 : g1 + w1 * w1 = r1 * r1)
    (h2 : g2 + w2 * w2 = r2 * r2)
    (h3 : g3 + w3 * w3 = r3 * r3)
    (hker : w1 * γ1 + w2 * γ2 + w3 * γ3 = 0) :
    g1 * γ1 + (-(w1 * w2)) * γ2 + (-(w1 * w3)) * γ3 = r1 * r1 * γ1 ∧
    (-(w2 * w1)) * γ1 + g2 * γ2 + (-(w2 * w3)) * γ3 = r2 * r2 * γ2 ∧
    (-(w3 * w1)) * γ1 + (-(w3 * w2)) * γ2 + g3 * γ3 = r3 * r3 * γ3 := by
  refine ⟨?_, ?_, ?_⟩
  · have : g1 = r1 * r1 - w1 * w1 := by linarith
    subst this; linear_combination (-w1) * hker
  · have : g2 = r2 * r2 - w2 * w2 := by linarith
    subst this; linear_combination (-w2) * hker
  · have : g3 = r3 * r3 - w3 * w3 := by linarith
    subst this; linear_combination (-w3) * hker
